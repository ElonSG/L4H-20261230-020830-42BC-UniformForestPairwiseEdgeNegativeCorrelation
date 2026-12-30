import Mathlib

namespace UniformForest

theorem paired_cross_marginals (r s t u : ℝ)
    (hm : 0 < (r+u)+(s+t)+(t+s)+(u+r)) :
    ((r+u)+(s+t))/((r+u)+(s+t)+(t+s)+(u+r)) = 1/2 ∧
      ((r+u)+(t+s))/((r+u)+(s+t)+(t+s)+(u+r)) = 1/2 := by
  constructor <;> field_simp [hm.ne'] <;> ring

theorem general_variance_scaling (D r s g g' : ℝ)
    (hD : 0 < D) (hm : 0 < r+s) :
    (let μ := (r+s)/D
     let p := r/(r+s)
     μ*p*(1-p) - (g+g')/(4*D^2)) =
    (4*r*s*D-(r+s)*(g+g'))/(4*(r+s)*D^2) := by
  dsimp only
  field_simp [hD.ne', hm.ne']
  ring

theorem paired_midpoint_ray_identity (D m X Y B K h w : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hw : 0 ≤ w) :
    let z := (m+w)/D
    let μ := m/D
    let E := 2*m*K+3*h^2
    let F := 3*X*Y+(D+m)*(3*m^3*B-4*m*E)
    let J := 3*m^2*B*(D+2*m)-4*m*E
    let L := 3*m^2*B
    48*m^2*D^4*(1+z) *
      ((X/(4*m*D^2))*(Y/(4*m*D^2))/(1+z) + z*(B/(16*D^2)) -
        K/(6*D^3) - (h/(2*D^2))^2/μ) =
      F+J*w+L*w^2 := by
  dsimp
  have hz : 0 < 1 + (m+w)/D := by positivity
  field_simp [hD.ne', hm.ne', hz.ne']
  ring

/-- A balanced triple of exponents yields a monomial times this
binomial square, with a nonnegative coefficient. -/
theorem scaled_binomial_square_nonnegative (c u v : ℝ) (hc : 0 ≤ c) :
    0 ≤ c*u^2 + c*v^2 - 2*c*u*v := by
  calc
    0 ≤ c*(u-v)^2 := mul_nonneg hc (sq_nonneg _)
    _ = _ := by ring

/-- The assembled center is fixed, while the variance numerators
retain each piece's own row and column centers. -/
theorem paired_midpoint_test (D m X Y B K h z : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hz : m/D ≤ z) (hB : 0 ≤ B)
    (hF : 0 ≤ 3*X*Y+(D+m)*(3*m^3*B-4*m*(2*m*K+3*h^2)))
    (hJ : 0 ≤ 3*m^2*B*(D+2*m)-4*m*(2*m*K+3*h^2)) :
    let result := (X/(4*m*D^2))*(Y/(4*m*D^2))/(1+z) + z*(B/(16*D^2)) -
      K/(6*D^3) - (h/(2*D^2))^2/(m/D)
    0 ≤ result ∧
      (0 < 3*X*Y+(D+m)*(3*m^3*B-4*m*(2*m*K+3*h^2)) → 0 < result) := by
  let w := D*(z-m/D)
  have hw : 0 ≤ w := mul_nonneg hD.le (sub_nonneg.mpr hz)
  have hzw : (m+w)/D = z := by
    dsimp [w]
    field_simp [hD.ne']
    ring
  have heq := paired_midpoint_ray_identity D m X Y B K h w hD hm hw
  dsimp only at heq
  rw [hzw] at heq
  dsimp only
  have hz' : 0 < z := (div_pos hm hD).trans_le hz
  have hscale : 0 < 48*m^2*D^4*(1+z) := by positivity
  have hjw : 0 ≤ (3*m^2*B*(D+2*m)-4*m*(2*m*K+3*h^2))*w :=
    mul_nonneg hJ hw
  have hlw : 0 ≤ (3*m^2*B)*w^2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hscale
    rw [heq]
    exact add_nonneg (add_nonneg hF hjw) hlw
  · intro hF'
    apply pos_of_mul_pos_right _ hscale.le
    rw [heq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hF' hjw) hlw

end UniformForest

#print axioms UniformForest.paired_cross_marginals
#print axioms UniformForest.general_variance_scaling
#print axioms UniformForest.paired_midpoint_ray_identity
#print axioms UniformForest.scaled_binomial_square_nonnegative
#print axioms UniformForest.paired_midpoint_test
