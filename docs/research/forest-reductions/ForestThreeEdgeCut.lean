import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace UniformForest

/-- The three crossing edges are grouped by their pair of endpoint components
in a choice of the two interior forests. -/
inductive CutPartition where
  | discrete
  | firstSecond
  | firstThird
  | secondThird
  | indiscrete

/-- After contracting the two interior forests the remaining graph is
bipartite with at most three edges. A cycle must be a parallel pair. -/
def CutPartition.allowed (partition : CutPartition) (i j k : Bool) : Bool :=
  match partition with
  | .discrete => true
  | .firstSecond => !(i && j)
  | .firstThird => !(i && k)
  | .secondThird => !(j && k)
  | .indiscrete => !((i && j) || (i && k) || (j && k))

structure ThreeCutMass (R : Type*) where
  discrete : R
  firstSecond : R
  firstThird : R
  secondThird : R
  indiscrete : R

variable {R : Type*} [CommRing R]

def ThreeCutMass.total (m : ThreeCutMass R) : R :=
  m.discrete + m.firstSecond + m.firstThird + m.secondThird + m.indiscrete

private def weightedChoice (r : R) (partition : CutPartition) (i j : Bool) : R :=
  (if partition.allowed i j false then 1 else 0) +
    (if partition.allowed i j true then r else 0)

/-- The mark weights are suppressed, since restoring them multiplies the
determinant by their product. `r` is the unmarked crossing edge's weight. -/
def threeCutTable (m : ThreeCutMass R) (r : R) (i j : Bool) : R :=
  m.discrete * weightedChoice r .discrete i j +
    m.firstSecond * weightedChoice r .firstSecond i j +
    m.firstThird * weightedChoice r .firstThird i j +
    m.secondThird * weightedChoice r .secondThird i j +
    m.indiscrete * weightedChoice r .indiscrete i j

theorem three_cut_difference (m : ThreeCutMass R) (r : R) :
    threeCutTable m r false true * threeCutTable m r true false -
      threeCutTable m r false false * threeCutTable m r true true =
    (1 + r)^2 * m.total * m.firstSecond +
      (1 + r) * (1 - r) * m.total * m.indiscrete +
      r^2 * (m.firstThird + m.indiscrete) * (m.secondThird + m.indiscrete) := by
  simp [threeCutTable, weightedChoice, CutPartition.allowed, ThreeCutMass.total]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem three_cut_nonnegative (m : ThreeCutMass R) (r : R)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (ht : 0 ≤ m.total)
    (h₁₂ : 0 ≤ m.firstSecond) (h₁₃ : 0 ≤ m.firstThird)
    (h₂₃ : 0 ≤ m.secondThird) (ha : 0 ≤ m.indiscrete) :
    threeCutTable m r false false * threeCutTable m r true true ≤
      threeCutTable m r false true * threeCutTable m r true false := by
  apply sub_nonneg.mp
  rw [three_cut_difference]
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ht) h₁₂)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hr₀)
        (sub_nonneg.mpr hr₁)) ht) ha))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg h₁₃ ha)) (add_nonneg h₂₃ ha))

theorem three_cut_strict_at_one (m : ThreeCutMass R)
    (ht : 0 < m.total) (h₁₂ : 0 ≤ m.firstSecond) (h₁₃ : 0 ≤ m.firstThird)
    (h₂₃ : 0 ≤ m.secondThird) (ha : 0 ≤ m.indiscrete)
    (hp : 0 < m.firstSecond + m.indiscrete) :
    threeCutTable m 1 false false * threeCutTable m 1 true true <
      threeCutTable m 1 false true * threeCutTable m 1 true false := by
  apply sub_pos.mp
  rw [three_cut_difference]
  simp only [sub_self, mul_zero, zero_mul, add_zero, one_pow, one_mul]
  by_cases hs : 0 < m.firstSecond
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (pow_pos (add_pos zero_lt_one zero_lt_one) _) ht) hs)
      (mul_nonneg (add_nonneg h₁₃ ha) (add_nonneg h₂₃ ha))
  · have ha' : 0 < m.indiscrete := by
      rwa [le_antisymm (le_of_not_gt hs) h₁₂, zero_add] at hp
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sq_nonneg _) ht.le) h₁₂)
      (mul_pos (add_pos_of_nonneg_of_pos h₁₃ ha') (add_pos_of_nonneg_of_pos h₂₃ ha'))

private def triangularPrism : ThreeCutMass ℚ := ⟨19, 7, 7, 7, 9⟩

theorem triangular_prism_table :
    threeCutTable triangularPrism 1 false false = 98 ∧
      threeCutTable triangularPrism 1 false true = 82 ∧
      threeCutTable triangularPrism 1 true false = 82 ∧
      threeCutTable triangularPrism 1 true true = 52 := by
  norm_num [threeCutTable, weightedChoice, CutPartition.allowed, triangularPrism]

/-- The weight restriction cannot be removed from the abstract five-mass
inequality using nonnegativity alone. These masses are an algebraic test. -/
theorem three_cut_abstract_boundary :
    let m : ThreeCutMass ℚ := ⟨1, 0, 0, 0, 1⟩
    threeCutTable m 2 false true * threeCutTable m 2 true false -
      threeCutTable m 2 false false * threeCutTable m 2 true true = -2 := by
  norm_num [threeCutTable, weightedChoice, CutPartition.allowed]

end UniformForest

#print axioms UniformForest.three_cut_difference
#print axioms UniformForest.three_cut_nonnegative
#print axioms UniformForest.three_cut_strict_at_one
#print axioms UniformForest.triangular_prism_table
#print axioms UniformForest.three_cut_abstract_boundary
