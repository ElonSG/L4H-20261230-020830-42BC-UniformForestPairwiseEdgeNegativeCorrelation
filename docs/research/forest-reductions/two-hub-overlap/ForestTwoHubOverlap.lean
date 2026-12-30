import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace UniformForest

variable {R : Type*} [CommRing R]

/-- Activity of a disconnected pair of terminals before inserting its mark. -/
def twoHubApart (a b c d : R) : R :=
  (1 + a + b) * (1 + c + d)

/-- The total activity of a pair with exactly one terminal joining the hubs. -/
def twoHubConnected (a b c d : R) : R :=
  a * b * (1 + c + d) + c * d * (1 + a + b)

/-- Disconnected activity when the mark between the terminals is forced. -/
def twoHubMarkedApart (a b c d : R) : R :=
  1 + (a + c) + (b + d)

/-- Connected activity when the mark is forced, with its own weight omitted. -/
def twoHubMarkedConnected (a b c d : R) : R :=
  (a + c) * (b + d)

/-- Attaching pieces between two hubs admits at most one piece joining both.
The outer piece excludes the two marked pieces, so its mark status is fixed. -/
def twoHubJoin (baseApart baseConnected leftApart leftConnected rightApart rightConnected : R) : R :=
  baseApart * (leftApart * rightApart + leftConnected * rightApart +
    leftApart * rightConnected) + baseConnected * leftApart * rightApart

/-- The two-terminal minor from a pair of arbitrary nonnegative attachment
rows has a difference of row products squared plus positive terms. The
identity itself holds over every commutative ring. -/
theorem twoHubMarkMinor (a b c d : R) :
    twoHubApart a b c d * twoHubMarkedConnected a b c d -
      twoHubMarkedApart a b c d * twoHubConnected a b c d =
    (a * d - b * c)^2 + a * d * (1 + a + d) + b * c * (1 + b + c) := by
  unfold twoHubApart twoHubMarkedConnected twoHubMarkedApart twoHubConnected
  ring

/-- The forest Rayleigh difference factors through the two local minors
and the square of the exterior's disconnected activity. -/
theorem twoHubJoinRayleigh (D C L P l p M Q m q : R) :
    twoHubJoin D C l p M Q * twoHubJoin D C L P m q -
      twoHubJoin D C L P M Q * twoHubJoin D C l p m q =
    D^2 * (L * p - l * P) * (M * q - m * Q) := by
  unfold twoHubJoin
  ring

/-- The factorized difference remains nonnegative when the two terminal
pairs have all eight hub attachments, including zero activity. -/
theorem twoHubOverlapNonpositive (D C a b c d e f g h : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    let L := twoHubApart a b c d
    let P := twoHubConnected a b c d
    let l := twoHubMarkedApart a b c d
    let p := twoHubMarkedConnected a b c d
    let M := twoHubApart e f g h
    let Q := twoHubConnected e f g h
    let m := twoHubMarkedApart e f g h
    let q := twoHubMarkedConnected e f g h
    twoHubJoin D C L P M Q * twoHubJoin D C l p m q ≤
      twoHubJoin D C l p M Q * twoHubJoin D C L P m q := by
  dsimp only
  apply sub_nonneg.mp
  rw [twoHubJoinRayleigh, twoHubMarkMinor, twoHubMarkMinor]
  positivity

/-- Strict sign is equivalent to a positive disconnected exterior mass
and a positive crossed pair of spoke weights on each marked piece. -/
theorem twoHubJoinRayleighStrict (D a b c d e f g h : ℝ)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    0 < D^2 *
      ((a*d - b*c)^2 + a*d*(1+a+d) + b*c*(1+b+c)) *
      ((e*h - f*g)^2 + e*h*(1+e+h) + f*g*(1+f+g)) ↔
      0 < D ∧ (0 < a*d ∨ 0 < b*c) ∧ (0 < e*h ∨ 0 < f*g) := by
  have test (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 < (x*v-y*u)^2 + x*v*(1+x+v) + y*u*(1+y+u) ↔ 0 < x*v ∨ 0 < y*u := by
    constructor
    · intro h
      by_contra! h'
      have h1 : x*v = 0 := le_antisymm h'.1 (mul_nonneg hx hv)
      have h2 : y*u = 0 := le_antisymm h'.2 (mul_nonneg hy hu)
      simp [h1,h2] at h
    · intro h
      rcases h with h | h
      · have hp : 0 < x*v*(1+x+v) := mul_pos h (by positivity)
        have hq : 0 ≤ y*u*(1+y+u) := by positivity
        linarith [sq_nonneg (x*v-y*u)]
      · have hp : 0 ≤ x*v*(1+x+v) := by positivity
        have hq : 0 < y*u*(1+y+u) := mul_pos h (by positivity)
        linarith [sq_nonneg (x*v-y*u)]
  have hL : 0 ≤ (a*d-b*c)^2 + a*d*(1+a+d) + b*c*(1+b+c) := by positivity
  have hR : 0 ≤ (e*h-f*g)^2 + e*h*(1+e+h) + f*g*(1+f+g) := by positivity
  have hB : 0 ≤ D^2 := sq_nonneg _
  have posProduct (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 < x*y ↔ 0 < x ∧ 0 < y := by
    constructor
    · intro hp
      refine ⟨lt_of_le_of_ne hx ?_, lt_of_le_of_ne hy ?_⟩
      · intro hz
        simp [← hz] at hp
      · intro hz
        simp [← hz] at hp
    · exact fun h => mul_pos h.1 h.2
  rw [posProduct _ _ (mul_nonneg hB hL) hR,
    posProduct _ _ hB hL, test _ _ _ _ ha hb hc hd, test _ _ _ _ he hf hg hh]
  have hs : 0 < D^2 ↔ 0 < D := by
    rw [pow_two, posProduct _ _ hD hD, and_self]
  rw [hs,and_assoc]

theorem twoHubOverlapUnitExample :
    let L := twoHubApart (1 : ℤ) 1 1 1
    let P := twoHubConnected (1 : ℤ) 1 1 1
    let l := twoHubMarkedApart (1 : ℤ) 1 1 1
    let p := twoHubMarkedConnected (1 : ℤ) 1 1 1
    (twoHubJoin 1 1 L P L P, twoHubJoin 1 1 l p L P,
      twoHubJoin 1 1 L P l p, twoHubJoin 1 1 l p l p) = (270,156,156,90) ∧
    (156 : ℤ)^2 - 270*90 = 36 := by decide

end UniformForest

#print axioms UniformForest.twoHubMarkMinor
#print axioms UniformForest.twoHubJoinRayleigh
#print axioms UniformForest.twoHubOverlapNonpositive
#print axioms UniformForest.twoHubJoinRayleighStrict
#print axioms UniformForest.twoHubOverlapUnitExample
