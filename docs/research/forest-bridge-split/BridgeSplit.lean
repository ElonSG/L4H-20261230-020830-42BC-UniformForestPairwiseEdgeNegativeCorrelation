import Mathlib
import Target

namespace ForestBridgeSplit

/-- The two lists of interior vertices after a bridge is deleted.
    A promotion removes its endpoint from the corresponding list. -/
theorem side_bounds (l r : ℕ) (hl : l ≤ 3) (hr : r ≤ 3) :
    l + r ≤ 6 ∧ max (l-1) r ≤ 3 ∧ max l (r-1) ≤ 3 ∧ max l r ≤ 3 := by
  omega

/-- Coefficients in the triangle reduction, in the order empty,
    first spoke, second spoke, bridge, and connected triple.
    The new spoke weights are x,y. The scale factor is t. -/
theorem triangle_coefficients (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) :
    let D := 1+x+y
    let S := t*D-x-y
    let a := x/(t*D)
    let b := y/(t*D)
    let e := x*y/D
    let r := e-x*y/(S*t*D)
    let k := 1-1/t
    let g := k*(1+1/t-a-b)
    0 < r ∧ 0 < k ∧ 0 < g ∧
    1/t^2 + k*a + k*b + g = 1 ∧
    1/(t^2*D) + g = S/(t*D) ∧
    x/(t^2*D) + k*a = a ∧ y/(t^2*D) + k*b = b ∧
    g*e = r*(1-a-b) ∧
    x*y/(t^2*D) + (k*a+k*b)*e = x*y/(S*t*D) + r*(a+b) := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have hD : 0 < 1+x+y := by positivity
  have hS : 0 < t*(1+x+y)-x-y := by nlinarith
  have hs : 1 < t*(1+x+y)-x-y := by nlinarith
  have hu : 0 < 1+1/t-x/(t*(1+x+y))-y/(t*(1+x+y)) := by
    field_simp
    nlinarith
  have hk : 0 < 1-1/t := by
    field_simp
    linarith
  refine ⟨?_, hk, mul_pos hk hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hprod : 1 < (t*(1+x+y)-x-y)*t := one_lt_mul_of_lt_of_le hs ht.le
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hD]
    have hb := mul_lt_mul_of_pos_right hprod hD
    rw [one_mul] at hb
    exact mul_lt_mul_of_pos_left hb (mul_pos hx hy)
  all_goals (field_simp; ring)

/-- The marked table with entries ordered by absence or presence.
    If A is the mass before inserting the two edges, B and C are
    the two single-edge admissible masses, and D the joint one. -/
theorem marked_counts (A B C D x y : ℝ) (h : A*D ≤ B*C) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y*D*(A+x*B+y*C+x*y*D) ≤ (x*B+x*y*D)*(y*C+x*y*D) := by
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)
  linarith

end ForestBridgeSplit
#print axioms ForestBridgeSplit.triangle_coefficients
#print axioms ForestBridgeSplit.marked_counts
