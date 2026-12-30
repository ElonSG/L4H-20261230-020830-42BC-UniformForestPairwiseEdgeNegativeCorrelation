import ForestMirroredMidpoint

namespace UniformForest

/-- The orbit has equal cross entries, equal adjusted triple entries,
and zero two-pair imbalance. The test polynomial is minimized at the
midpoint whenever the common variance is nonnegative. -/
theorem balanced_orbit_polynomial (q g H s t : ℝ) :
    q * ((1-s)^2*(1-t)^2 + (1-s)^2*t^2 + s^2*(1-t)^2 + s^2*t^2) -
        g * (s^2 + (1-s)^2 + t^2 + (1-t)^2) + H/2 =
      q/4 - g + H/2 + (q-2*g)*((s-1/2)^2+(t-1/2)^2) +
        4*q*(s-1/2)^2*(t-1/2)^2 := by
  ring

/-- In the eight-copy orbit the cross mass is eight times the local
mass and each variance numerator is four times the sum of the two
local midpoint numerators. The other invariant numerators scale by eight. -/
theorem eight_copy_midpoint_test (D m X Y B K z : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hz : 8*m/D ≤ z)
    (hB : 0 ≤ B)
    (hF : 0 ≤ 6*(X+Y)^2 + (D+8*m)*(24*m*B-8*K))
    (hJ : 0 ≤ 3*B*(D+16*m)-8*K) :
    0 ≤ ((X+Y)/D^2)^2/(1+z) + z*B/(2*D^2) - 4*K/(3*D^3) := by
  have hF' : 0 ≤
      3*(8*m)*(4*(X+Y))*(4*(X+Y)) +
        (D+8*m)*(3*(8*m)^2*(8*B)-4*(2*(8*m)*(8*K)+3*(0 : ℝ)^2)) :=
    calc
      0 ≤ 64*m * (6*(X+Y)^2 + (D+8*m)*(24*m*B-8*K)) :=
        mul_nonneg (by positivity) hF
      _ = _ := by ring
  have hJ' : 0 ≤ 3*(8*m)*(8*B)*(D+2*(8*m)) -
      4*(2*(8*m)*(8*K)+3*(0 : ℝ)^2) :=
    calc
      0 ≤ 64*m * (3*B*(D+16*m)-8*K) := mul_nonneg (by positivity) hJ
      _ = _ := by ring
  have hmid := (mirrored_midpoint_test D (8*m) (4*(X+Y)) (4*(X+Y))
    (8*B) (8*K) 0 z hD (by positivity) hz (by positivity) hF' hJ').1
  norm_num at hmid
  have hzp : 0 < 1 + z := by
    have hz' := (div_pos (show 0 < 8*m by positivity) hD).trans_le hz
    positivity
  apply sub_nonneg.mpr
  convert hmid using 1 <;> field_simp [hD.ne', hzp.ne'] <;> ring

/-- The coefficient certificate at the midpoint implies the local
test at every pair of centers for the balanced eight-copy orbit. -/
theorem eight_copy_local_test (D m X Y B K z s t : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hz : 8*m/D ≤ z)
    (hvar : 0 ≤ X+Y) (hB : 0 ≤ B)
    (hF : 0 ≤ 6*(X+Y)^2 + (D+8*m)*(24*m*B-8*K))
    (hJ : 0 ≤ 3*B*(D+16*m)-8*K) :
    let V := (X+Y)/D^2
    let q := 2*m/D
    let shifted := V*((s-1/2)^2+(t-1/2)^2) + 4*q*(s-1/2)^2*(t-1/2)^2
    0 ≤ V^2/(1+z) + z*(B/(2*D^2) + shifted) - 4*K/(3*D^3) := by
  dsimp
  have hmid := eight_copy_midpoint_test D m X Y B K z hD hm hz hB hF hJ
  have hz0 : 0 ≤ z := (div_pos (by positivity) hD).le.trans hz
  have hs : 0 ≤
      (X+Y)/D^2*((s-1/2)^2+(t-1/2)^2) +
        4*(2*m/D)*(s-1/2)^2*(t-1/2)^2 := by positivity
  rw [mul_add, ← add_assoc, add_sub_right_comm]
  simpa only [mul_div_assoc] using add_nonneg hmid (mul_nonneg hz0 hs)

/-- At positive cross mass a strictly positive constant term gives a
strict test at all centers. The variable w measures distance along the ray. -/
theorem eight_copy_strict_test (D m X Y B K z s t : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hz : 8*m/D ≤ z)
    (hvar : 0 ≤ X+Y) (hB : 0 ≤ B)
    (hF : 0 < 6*(X+Y)^2 + (D+8*m)*(24*m*B-8*K))
    (hJ : 0 ≤ 3*B*(D+16*m)-8*K) :
    let V := (X+Y)/D^2
    let q := 2*m/D
    let shifted := V*((s-1/2)^2+(t-1/2)^2) + 4*q*(s-1/2)^2*(t-1/2)^2
    0 < V^2/(1+z) + z*(B/(2*D^2) + shifted) - 4*K/(3*D^3) := by
  dsimp
  have hz' : 0 < z := (div_pos (by positivity) hD).trans_le hz
  have hzp : 0 < 1 + z := by positivity
  have hw : 0 ≤ D*z-8*m := sub_nonneg.mpr (by
    rw [mul_comm D z]
    exact (div_le_iff₀ hD).mp hz)
  have hmid : 0 < ((X+Y)/D^2)^2/(1+z) + z*B/(2*D^2) - 4*K/(3*D^3) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 6*D^4*(1+z) by positivity)
    calc
      0 < (6*(X+Y)^2 + (D+8*m)*(24*m*B-8*K)) +
          (3*B*(D+16*m)-8*K)*(D*z-8*m) + 3*B*(D*z-8*m)^2 :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hF (mul_nonneg hJ hw))
          (by positivity)
      _ = _ := by
        field_simp [hD.ne', hzp.ne']
        ring
  have hs : 0 ≤ (X+Y)/D^2*((s-1/2)^2+(t-1/2)^2) +
      4*(2*m/D)*(s-1/2)^2*(t-1/2)^2 := by positivity
  rw [mul_add, ← add_assoc, add_sub_right_comm]
  simpa only [mul_div_assoc] using add_pos_of_pos_of_nonneg hmid (mul_nonneg hz'.le hs)

end UniformForest

#print axioms UniformForest.balanced_orbit_polynomial
#print axioms UniformForest.eight_copy_midpoint_test
#print axioms UniformForest.eight_copy_local_test
#print axioms UniformForest.eight_copy_strict_test
