import NSTorus.StarRoundTrip

/-!
Replay the signed 16-bit little-endian return words produced by NS-Regularity.
Run `lake env lean --run NSTorus/CheckStarRoundTripTape.lean <return.i16le>`.
-/

open NSTorus.StarRoundTrip

private def signedWord (tape : ByteArray) (i : Nat) : Int :=
  let raw := (tape.get! (2*i)).toNat + 256*(tape.get! (2*i+1)).toNat
  if raw < 32768 then Int.ofNat raw else Int.ofNat raw - 65536

def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | throw (IO.userError "expected one signed 16-bit tape path")
  let tape ← IO.FS.readBinFile path
  unless tape.size == 120122 do
    throw (IO.userError s!"expected 120122 bytes, found {tape.size}")
  for i in [:60061] do
    let x := Int.ofNat i - 30030
    let q := signedWord tape i
    unless decide (CertifiedWordError q x) do
      throw (IO.userError s!"word {q} exceeds the certified error for source {x}")
    unless decodeWord q == x do
      throw (IO.userError s!"word {q} decodes to {decodeWord q} at source {x}")
  IO.println "60061 signed words satisfy the certified error bound and recover their source"
  return 0
