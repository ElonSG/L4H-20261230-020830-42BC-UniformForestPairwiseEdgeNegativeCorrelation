import Mathlib

open scoped BigOperators

namespace UniformForest

section Composition

variable {ι : Type*} [Fintype ι]

/-- The quadratic loss in the signed pairing coordinate is controlled by
the sum of the local losses. -/
private theorem pairing_loss_le (mass imbalance : ι → ℝ)
    (positive : ∀ i, 0 < mass i) (total : ℝ)
    (total_eq : total = ∑ i, mass i) (total_pos : 0 < total) :
    (∑ i, imbalance i) ^ 2 / total ≤ ∑ i, imbalance i ^ 2 / mass i := by
  let center := (∑ i, imbalance i) / total
  have center_eq : center * total = ∑ i, imbalance i :=
    div_mul_cancel₀ _ total_pos.ne'
  have nonnegative : 0 ≤ ∑ i, (imbalance i - center * mass i) ^ 2 / mass i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (positive i).le
  have expanded :
      (∑ i, (imbalance i - center * mass i) ^ 2 / mass i) =
        (∑ i, imbalance i ^ 2 / mass i) - 2 * center * (∑ i, imbalance i) +
          center ^ 2 * total := by
    calc
      _ = ∑ i, (imbalance i ^ 2 / mass i - 2 * center * imbalance i +
          center ^ 2 * mass i) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(positive i).ne']
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← total_eq]
  rw [expanded, ← center_eq] at nonnegative
  have cancellation : (center * total) ^ 2 / total = center ^ 2 * total := by
    field_simp [total_pos.ne']
  rw [← center_eq, cancellation]
  linarith

/-- Quantitative form of Titov's parallel-gluing implication. The local
premises are his test (2) at the global centres and total mass. The
expression on the right is his identity (1). -/
theorem composition_rayleigh_lower_bound
    (mass leftVar rightVar imbalance localTerm : ι → ℝ)
    (total leftTotal rightTotal cross : ℝ)
    (positive : ∀ i, 0 < mass i) (total_eq : total = ∑ i, mass i)
    (total_pos : 0 < total)
    (left_nonneg : ∀ i, 0 ≤ leftVar i) (right_nonneg : ∀ i, 0 ≤ rightVar i)
    (left_dominates : (∑ i, leftVar i) ≤ leftTotal)
    (right_dominates : (∑ i, rightVar i) ≤ rightTotal)
    (local_test : ∀ i,
      imbalance i ^ 2 / mass i ≤
        leftVar i * rightVar i / (1 + total) + localTerm i) :
    (1 + total) * (2 * cross ^ 2 + total * (cross + (∑ i, imbalance i) / total) ^ 2) ≤
      leftTotal * rightTotal +
        (1 + total) * ((∑ i, localTerm i) + (2 + total) * cross ^ 2 +
          2 * (∑ i, imbalance i) * cross) := by
  have denominator_pos : 0 < 1 + total := by linarith
  have left_sum_nonneg : 0 ≤ ∑ i, leftVar i :=
    Finset.sum_nonneg fun i _ => left_nonneg i
  have right_sum_nonneg : 0 ≤ ∑ i, rightVar i :=
    Finset.sum_nonneg fun i _ => right_nonneg i
  have product_le : (∑ i, leftVar i * rightVar i) ≤ leftTotal * rightTotal := by
    calc
      _ ≤ ∑ i, leftVar i * (∑ j, rightVar j) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => right_nonneg j) (Finset.mem_univ i)) (left_nonneg i)
      _ = (∑ i, leftVar i) * (∑ j, rightVar j) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul left_dominates right_dominates right_sum_nonneg
        (left_sum_nonneg.trans left_dominates)
  have local_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_test i
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at local_sum
  have loss_le :
      (∑ i, imbalance i) ^ 2 / total ≤
        leftTotal * rightTotal / (1 + total) + ∑ i, localTerm i :=
    (pairing_loss_le mass imbalance positive total total_eq total_pos).trans
      (local_sum.trans (add_le_add_left (div_le_div_of_nonneg_right product_le
        denominator_pos.le) _))
  let h := ∑ i, imbalance i
  calc
    _ = (1 + total) * (h ^ 2 / total + (2 + total) * cross ^ 2 + 2 * h * cross) := by
      field_simp [total_pos.ne']
      ring
    _ ≤ (1 + total) * (leftTotal * rightTotal / (1 + total) +
        (∑ i, localTerm i) + (2 + total) * cross ^ 2 + 2 * h * cross) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left loss_le _) _) denominator_pos.le
    _ = _ := by
      field_simp [denominator_pos.ne']
      ring

end Composition

end UniformForest

#print axioms UniformForest.composition_rayleigh_lower_bound
