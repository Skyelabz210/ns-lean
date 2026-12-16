import Std

/-!
# Signed sources and four-sample return records

The six small prime channels encode a primary residue. The residue at the
adjacent modulus distinguishes the signed representatives in the source window.
On return, a four-sample mixed difference cancels constant and one-coordinate
terms. After clearing denominators, a strict half-cell bound guarantees exact
decoding. The model error in that bound is an explicit hypothesis.
-/

namespace NSTorus.StarRoundTrip

def primary (x : Int) : Int := x % 30030

def sister (x : Int) : Int := x % 30031

/-- The coefficients are the usual CRT idempotents for 2, 3, 5, 7, 11, 13. -/
def primaryCRT (r2 r3 r5 r7 r11 r13 : Int) : Int :=
  (15015*r2 + 20020*r3 + 6006*r5 + 25740*r7 + 16380*r11 + 6930*r13) % 30030

theorem primaryCRT_correct (x : Int) :
    primaryCRT (x%2) (x%3) (x%5) (x%7) (x%11) (x%13) = primary x := by
  unfold primaryCRT primary
  have h : 15015*(x%2) + 20020*(x%3) + 6006*(x%5) + 25740*(x%7) +
      16380*(x%11) + 6930*(x%13) =
      x + (3*x - (x/2 + 2*(x/3) + x/5 + 6*(x/7) + 6*(x/11) + 3*(x/13))) *
        30030 := by omega
  rw [h, Int.add_mul_emod_self]

/-- Read canonical residues of a source between -30030 and 30030, inclusive. -/
def decodeSource (p s : Int) : Option Int :=
  if 0 ≤ p ∧ p < 30030 then
    if s = p then some p
    else if s = p+1 then some (p-30030)
    else if p = 0 ∧ s = 30030 then some 30030
    else none
  else none

theorem decodeSource_correct (x : Int) (lo : -30030 ≤ x) (hi : x ≤ 30030) :
    decodeSource (primary x) (sister x) = some x := by
  unfold primary sister decodeSource
  by_cases neg : x < 0
  · have hp : x % 30030 = x + 30030 := by omega
    have hs : x % 30031 = x + 30031 := by omega
    rw [hp, hs]
    split <;> try omega
    split <;> try omega
    split <;> simp_all <;> omega
  · by_cases endpoint : x = 30030
    · subst x
      decide
    · have hp := Int.emod_eq_of_lt (a := x) (b := 30030) (by omega) (by omega)
      have hs := Int.emod_eq_of_lt (a := x) (b := 30031) (by omega) (by omega)
      simp [hp, hs, show 0 ≤ x ∧ x < 30030 by omega]

theorem endpoint_channels :
    (primary (-30030), primary 0, primary 30030) = (0, 0, 0) ∧
    (sister (-30030), sister 0, sister 30030) = (1, 0, 30030) := by decide

/-- Values at angular coordinates (0,0), (π,0), (0,π), and (π,π) in x,z. -/
structure Samples (α : Type) where
  origin : α
  x : α
  z : α
  xz : α

/-- The four-sample numerator. The normalized mixed observation divides by four. -/
def numerator [Sub α] [Add α] (s : Samples α) : α :=
  s.origin - s.x - s.z + s.xz

/-- The function type used by the repository's N = 32 vector field. -/
abbrev Grid32 (α : Type) := Fin 32 → Fin 32 → Fin 32 → α × α × α

/-- For mode eight on N = 32, a shift of two grid indices advances phase by π. -/
def sampleXZ (f : Fin 32 → Fin 32 → Fin 32 → α) : Samples α :=
  ⟨f 0 0 0, f 2 0 0, f 0 0 2, f 2 0 2⟩

def sampleX (u : Grid32 α) : Samples α :=
  sampleXZ (fun i j k => (u i j k).1)

/-- The cosine of the four successive quarter-period phases, in integer units. -/
def quarterCos (i : Fin 32) : Int :=
  match i.val % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

def quarterSin (i : Fin 32) : Int :=
  match i.val % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- Raw mode-eight vorticity used by the N32 fixture, component by component. -/
def initialVorticity (x : Int) : Grid32 Int := fun i j k =>
  (8*30030*quarterCos j, 8*30030*quarterCos k, 8*x*quarterCos i)

theorem initial_z_observation (x : Int) :
    (initialVorticity x 0 0 0).2.2 = 8*x := by
  change 8*x*1 = 8*x
  exact Int.mul_one _

theorem initial_mixed_vanishes (x : Int) :
    numerator (sampleX (initialVorticity x)) = 0 := by rfl

/-- The angular vorticity equation's initial x-component polynomial evaluated
on the grid, in units of 30030, for viscosity one and amplitude x/30030. -/
def initialXSlope (x : Int) (i j k : Fin 32) : Int :=
  x * (quarterSin i * quarterSin j + quarterCos i * quarterCos k) - 30030 * quarterCos j

theorem initial_slope_numerator (x : Int) :
    numerator (sampleXZ (initialXSlope x)) = 4*x := by
  change (x*1-30030) - (x*(-1)-30030) - (x*(-1)-30030) + (x*1-30030) = 4*x
  omega

/-- Componentwise application of a scalar map on the same finite grid. -/
def mapGrid (f : α → β) (u : Grid32 α) : Grid32 β := fun i j k =>
  let v := u i j k
  (f v.1, f v.2.1, f v.2.2)

theorem numerator_mapGrid {α : Type} [Add α] [Sub α] (cast : Int → α)
    (add : ∀ a b, cast (a+b) = cast a + cast b)
    (sub : ∀ a b, cast (a-b) = cast a - cast b) (u : Grid32 Int) :
    numerator (sampleX (mapGrid cast u)) = cast (numerator (sampleX u)) := by
  simp only [numerator, sampleX, sampleXZ, mapGrid, add, sub]

theorem mixed_mode (c a b m : Int) :
    numerator (⟨c+a+b+m, c-a+b-m, c+a-b-m, c-a-b+m⟩ : Samples Int) = 4*m := by
  dsimp only [numerator]
  omega

/-- A closed integer error interval for a measured and an ideal value. -/
def Within (measured expected radius : Int) : Prop :=
  -radius ≤ measured - expected ∧ measured - expected ≤ radius

structure SampleErrors (measured ideal : Samples Int) (e : Int) : Prop where
  origin : Within measured.origin ideal.origin e
  x : Within measured.x ideal.x e
  z : Within measured.z ideal.z e
  xz : Within measured.xz ideal.xz e

theorem four_sample_error {measured ideal : Samples Int} {e : Int}
    (errors : SampleErrors measured ideal e) :
    Within (numerator measured) (numerator ideal) (4*e) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := errors
  unfold Within numerator
  constructor <;> omega

/-- Independent sensor errors can realize the full factor of four. -/
theorem four_sample_error_attained (e : Int) (nonnegative : 0 ≤ e) :
    let measured : Samples Int := ⟨e, -e, -e, e⟩
    let ideal : Samples Int := ⟨0, 0, 0, 0⟩
    SampleErrors measured ideal e ∧ numerator measured - numerator ideal = 4*e := by
  dsimp only
  constructor
  · constructor <;> constructor <;> dsimp <;> omega
  · dsimp only [numerator]
    omega

/-- A strict half-cell bound for the ratio n/scale around the signed source x. -/
def InCell (n scale x : Int) : Prop :=
  -scale < 2*(n-scale*x) ∧ 2*(n-scale*x) < scale

/-- Exact floor of n/scale + 1/2 for positive scale. -/
def roundScaled (n scale : Int) : Int := (2*n + scale) / (2*scale)

/-- The scaled observation 1 is equidistant from sources 0 and 1 at scale 2. -/
theorem midpoint_tie :
    Within 1 (2*0) 1 ∧ Within 1 (2*1) 1 ∧ roundScaled 1 2 = 1 := by
  unfold Within
  decide

theorem roundScaled_correct {n scale x : Int} (positive : 0 < scale)
    (cell : InCell n scale x) : roundScaled n scale = x := by
  obtain ⟨lower, upper⟩ := cell
  have hd : 0 < 2*scale := by omega
  have lb : x*(2*scale) ≤ 2*n+scale := by
    rw [Int.mul_comm x, Int.mul_assoc]
    omega
  have ub : 2*n+scale < (x+1)*(2*scale) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm x, Int.mul_assoc]
    omega
  have ha := Int.le_ediv_of_mul_le hd lb
  have hb := Int.ediv_lt_of_lt_mul hd ub
  unfold roundScaled
  omega

/-- Two positively ordered sources have strictly ordered integer records
when measured against the same scale and each satisfies its error bound. -/
theorem records_ordered {nx ny scale x y : Int} (positive : 0 < scale)
    (hx : InCell nx scale x) (hy : InCell ny scale y) (order : x < y) : nx < ny := by
  obtain ⟨_, upper⟩ := hx
  obtain ⟨lower, _⟩ := hy
  have gap := Int.mul_le_mul_of_nonneg_left (a := x+1) (b := y) (c := scale)
    (by omega) (by omega)
  rw [Int.mul_add, Int.mul_one] at gap
  omega

/-- For a signed 23-fractional-bit word q and gain 49939711/12884901888,
the calibrated coordinate is wordNumerator q divided by 49939711. -/
def wordNumerator (q : Int) : Int := 30030*q*1536

def decodeWord (q : Int) : Int := roundScaled (wordNumerator q) 49939711

/-- The exact upper bound from the positive-time certificate, written after
clearing both denominators. Its units are those of the decoded coordinate. -/
def CertifiedWordError (q x : Int) : Prop :=
  Within (1227318337536 * (wordNumerator q - 49939711*x)) 0 (567909253639*49939711)

instance (q x : Int) : Decidable (CertifiedWordError q x) := by
  unfold CertifiedWordError Within
  infer_instance

theorem certified_word_cell {q x : Int} (bound : CertifiedWordError q x) :
    InCell (wordNumerator q) 49939711 x := by
  obtain ⟨lower, upper⟩ := bound
  unfold InCell
  constructor <;> omega

theorem decodeWord_correct {q x : Int} (bound : CertifiedWordError q x) :
    decodeWord q = x :=
  roundScaled_correct (by decide) (certified_word_cell bound)

theorem calibrated_round_trip {q x : Int} (lo : -30030 ≤ x) (hi : x ≤ 30030)
    (bound : CertifiedWordError q x) :
    decodeSource (primary (decodeWord q)) (sister (decodeWord q)) = some x := by
  rw [decodeWord_correct bound]
  exact decodeSource_correct x lo hi

theorem certified_words_ordered {q₁ q₂ x y : Int} (hx : CertifiedWordError q₁ x)
    (hy : CertifiedWordError q₂ y) (order : x < y) : q₁ < q₂ := by
  have h := records_ordered (by decide) (certified_word_cell hx) (certified_word_cell hy) order
  unfold wordNumerator at h
  omega

theorem recorded_words :
    decodeWord (-32513) = -30030 ∧ decodeWord 0 = 0 ∧ decodeWord 2219 = 2050 ∧
    decodeWord 14093 = 13017 ∧ decodeWord 32513 = 30030 := by decide

/-- Each of four sensor errors contributes at most e units. The ideal mixed
numerator may differ from scale*x by an additional r units. -/
theorem four_sample_cell {measured ideal : Samples Int} {e r scale x : Int}
    (errors : SampleErrors measured ideal e)
    (model : Within (numerator ideal) (scale*x) r)
    (margin : 2*(4*e+r) < scale) : InCell (numerator measured) scale x := by
  obtain ⟨ml, mu⟩ := four_sample_error errors
  obtain ⟨pl, pu⟩ := model
  unfold InCell
  constructor <;> omega

theorem four_sample_round_trip {measured ideal : Samples Int} {e r scale x : Int}
    (lo : -30030 ≤ x) (hi : x ≤ 30030) (positive : 0 < scale)
    (errors : SampleErrors measured ideal e)
    (model : Within (numerator ideal) (scale*x) r) (margin : 2*(4*e+r) < scale) :
    let returned := roundScaled (numerator measured) scale
    returned = x ∧ decodeSource (primary returned) (sister returned) = some x := by
  have recovered := roundScaled_correct positive (four_sample_cell errors model margin)
  exact ⟨recovered, recovered ▸ decodeSource_correct x lo hi⟩

end NSTorus.StarRoundTrip
