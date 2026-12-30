import Mathlib
namespace UniformForest

abbrev MarkTable := Bool → Bool → ℚ

def markDet (M : MarkTable) : ℚ :=
  M false false * M true true - M false true * M true false

private def markProbability (absent present : ℚ) (state mark : Bool) : ℚ :=
  if mark then (if state then present else absent)
  else 1 - (if state then present else absent)

def randomizeMarks (M : MarkTable) (a0 a1 b0 b1 : ℚ) : MarkTable := fun i j =>
  markProbability a0 a1 false i * markProbability b0 b1 false j * M false false +
  markProbability a0 a1 false i * markProbability b0 b1 true j * M false true +
  markProbability a0 a1 true i * markProbability b0 b1 false j * M true false +
  markProbability a0 a1 true i * markProbability b0 b1 true j * M true true

theorem randomized_mark_determinant (M : MarkTable) (a0 a1 b0 b1 : ℚ) :
    markDet (randomizeMarks M a0 a1 b0 b1) = (a1 - a0) * (b1 - b0) * markDet M := by
  simp only [markDet, randomizeMarks, markProbability, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem same_mark_sign (M : MarkTable) {a0 a1 b0 b1 : ℚ} (ha : a0 < a1) (hb : b0 < b1) :
    markDet (randomizeMarks M a0 a1 b0 b1) ≤ 0 ↔ markDet M ≤ 0 := by
  rw [randomized_mark_determinant]
  have hp : 0 < (a1 - a0) * (b1 - b0) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  constructor
  · intro h
    by_contra! hpos
    exact (not_lt_of_ge h) (mul_pos hp hpos)
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le

private def weightedSquare : MarkTable
  | false, false => 144
  | false, true => 48
  | true, false => 48
  | true, true => 15

theorem subdivided_square :
    let M := randomizeMarks weightedSquare (1/3) 1 (1/3) 1
    M false false = 64 ∧ M false true = 64 ∧ M true false = 64 ∧
      M true true = 63 ∧ markDet M = -64 := by
  norm_num [randomizeMarks, markDet, markProbability, weightedSquare]

end UniformForest

#print axioms UniformForest.same_mark_sign
#print axioms UniformForest.subdivided_square
