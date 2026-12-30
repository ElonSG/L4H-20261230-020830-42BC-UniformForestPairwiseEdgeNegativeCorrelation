import Mathlib

namespace UniformForest

/-- The normalized total has midpoint centers if the two diagonal
cross masses agree and the two off-diagonal masses agree. -/
theorem mirrored_centers (r s t u : ℝ) (hu : u = r) (ht : t = s)
    (hm : 0 < r+s+t+u) :
    (r+s)/(r+s+t+u) = 1/2 ∧ (r+t)/(r+s+t+u) = 1/2 := by
  subst u
  subst t
  constructor <;> field_simp [hm.ne'] <;> ring

/-- The square of the signed imbalance is preserved by reversal of
either marked pair. -/
theorem reversed_pair_loss (h m : ℝ) : (-h)^2/m = h^2/m := by ring

/-- At both centers equal to one half, the four first terms of the
center polynomial have equal multipliers. -/
theorem midpoint_center_polynomial
    (q₁ q₂ q₃ q₄ g₁ g₂ g₃ g₄ H h : ℝ) :
    let p : ℝ := 1/2
    (q₁*(1-p)^2*(1-p)^2 + q₂*(1-p)^2*p^2 +
      q₃*p^2*(1-p)^2 + q₄*p^2*p^2) -
      (g₁*p^2 + g₂*(1-p)^2 + g₃*p^2 + g₄*(1-p)^2) +
      (H + h*(2*p-1)*(2*p-1))/2 =
    (q₁+q₂+q₃+q₄)/16 - (g₁+g₂+g₃+g₄)/4 + H/2 := by
  dsimp
  ring

/-- Positive scaling gives the three coefficient expressions in the
mirror-symmetric midpoint certificate. -/
theorem midpoint_ray_identity (D m X Y B K h w : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hw : 0 ≤ w) :
    let z := (m+w)/D
    let μ := m/D
    let E := 2*m*K+3*h^2
    let F := 3*m*X*Y+(D+m)*(3*m^2*B-4*E)
    let J := 3*m*B*(D+2*m)-4*E
    let L := 3*m*B
    48*m*D^4*(1+z) *
      ((X/(4*D^2))*(Y/(4*D^2))/(1+z) + z*(B/(16*D^2)) -
        K/(6*D^3) - (h/(2*D^2))^2/μ) =
      F+J*w+L*w^2 := by
  dsimp
  have hz : 0 < 1 + (m+w)/D := by positivity
  field_simp [hD.ne', hm.ne', hz.ne']
  ring

/-- Soundness of the local coefficient inequalities on the full
nonnegative ray, with an optional strict constant term. -/
theorem mirrored_midpoint_test (D m X Y B K h z : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hz : m/D ≤ z)
    (hB : 0 ≤ B)
    (hF : 0 ≤ 3*m*X*Y+(D+m)*(3*m^2*B-4*(2*m*K+3*h^2)))
    (hJ : 0 ≤ 3*m*B*(D+2*m)-4*(2*m*K+3*h^2)) :
    let result := (X/(4*D^2))*(Y/(4*D^2))/(1+z) + z*(B/(16*D^2)) -
      K/(6*D^3) - (h/(2*D^2))^2/(m/D)
    0 ≤ result ∧
      (0 < 3*m*X*Y+(D+m)*(3*m^2*B-4*(2*m*K+3*h^2)) → 0 < result) := by
  let w := D*(z-m/D)
  have hw : 0 ≤ w := mul_nonneg hD.le (sub_nonneg.mpr hz)
  have hzw : (m+w)/D = z := by
    dsimp [w]
    field_simp [hD.ne']
    ring
  have heq := midpoint_ray_identity D m X Y B K h w hD hm hw
  dsimp only at heq
  rw [hzw] at heq
  dsimp only
  have hz' : 0 < z := (div_pos hm hD).trans_le hz
  have hscale : 0 < 48*m*D^4*(1+z) := by positivity
  have hjw : 0 ≤ (3*m*B*(D+2*m)-4*(2*m*K+3*h^2))*w :=
    mul_nonneg hJ hw
  have hlw : 0 ≤ (3*m*B)*w^2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hscale
    rw [heq]
    exact add_nonneg (add_nonneg hF hjw) hlw
  · intro hF'
    apply pos_of_mul_pos_right _ hscale.le
    rw [heq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hF' hjw) hlw

end UniformForest

#print axioms UniformForest.mirrored_centers
#print axioms UniformForest.reversed_pair_loss
#print axioms UniformForest.midpoint_center_polynomial
#print axioms UniformForest.midpoint_ray_identity
#print axioms UniformForest.mirrored_midpoint_test
