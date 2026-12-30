import Mathlib

namespace UniformForest


/-- All four terminal rows touch the single interior vertex. Their scalar
attachments are proportional on any pairing of the rows. -/
theorem singleton_proportional (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ r s w : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ w ∧ r + s = 1 ∧ a = r * w ∧ b = s * w := by
  by_cases h : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp [ha0], by simp [hb0]⟩
  · have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    refine ⟨a / (a + b), b / (a + b), a + b, div_nonneg ha hp.le,
      div_nonneg hb hp.le, hp.le, ?_, ?_, ?_⟩
    · rw [← add_div, div_self hp.ne']
    · exact (div_mul_cancel₀ a hp.ne').symm
    · exact (div_mul_cancel₀ b hp.ne').symm

/-- A five-edge crossed tree touches all four terminals. Its first and
second terminal rows are linearly independent, and so are its third
and fourth rows. The two row pairs are the endpoints of the marks. -/
def crossedAttachments (i : Fin 4) : Fin 2 → ℚ :=
  ![![1,0], ![0,1], ![1,0], ![0,1]] i

theorem crossed_minors :
    (∀ i, crossedAttachments i 0 + crossedAttachments i 1 = 1) ∧
    (∀ j, crossedAttachments 0 j * crossedAttachments 1 j = 0) ∧
    crossedAttachments 0 0 * crossedAttachments 1 1 -
      crossedAttachments 0 1 * crossedAttachments 1 0 = 1 ∧
    crossedAttachments 2 0 * crossedAttachments 3 1 -
      crossedAttachments 2 1 * crossedAttachments 3 0 = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [crossedAttachments]
  constructor
  · intro i
    fin_cases i <;> norm_num [crossedAttachments]
  norm_num [crossedAttachments]

/-- The eleven edges in the matching-cut expansion of the crossed tree.
The original vertices 0–3 are the exterior terminals. The small shore
has vertices 6–9. -/
def crossedCutEdges : Fin 11 → Fin 10 × Fin 10 :=
  ![(0,4), (2,4), (1,5), (3,5), (4,5),
    (0,6), (6,7), (7,1), (2,8), (8,9), (9,3)]

private def smallShore (v : Fin 10) : Bool := 6 ≤ v.val

def crossingIds : List (Fin 11) := (List.finRange 11).filter fun i =>
  smallShore (crossedCutEdges i).1 != smallShore (crossedCutEdges i).2

def smallShoreIds : List (Fin 11) := (List.finRange 11).filter fun i =>
  smallShore (crossedCutEdges i).1 && smallShore (crossedCutEdges i).2

theorem crossed_cut_geometry :
    crossingIds = [5,7,8,10] ∧ smallShoreIds = [6,9] ∧
    (crossingIds.flatMap fun i => [(crossedCutEdges i).1, (crossedCutEdges i).2]).Nodup := by
  unfold crossingIds smallShoreIds
  decide +kernel

/-- Exact Rayleigh difference for the bare crossed tree with arbitrary
nonnegative activities. The first path uses arm weights a,b and the
second uses c,d. The link weight is t. -/
theorem crossed_tree_rayleigh_difference (a b c d t : ℚ) :
    let first := (1 + a) * (1 + b)
    let second := (1 + c) * (1 + d)
    let n := (1 + t) * first * second
    let f := t * a * b * second
    let g := t * c * d * first
    (n - f) * (n - g) - n * (n - f - g + (t - 1) * a * b * c * d) =
      a * b * c * d * first * second := by
  dsimp
  ring

theorem crossed_unit_control :
    let total : ℚ := 5 / 7
    let cross : ℚ := 3 / 28
    let imbalance : ℚ := -1 / 196
    let rayleigh : ℚ := (28 * 28 - 32 * 24) / 14 ^ 2
    (1 + total) * (2 * cross ^ 2 + total * (cross + imbalance / total) ^ 2)
      = 177 / 3430 ∧
    177 / 3430 ≤ rayleigh ∧ rayleigh = 4 / 49 ∧
    (512 : ℤ) * 480 - 496 * 496 = -256 := by
  norm_num

end UniformForest

#print axioms UniformForest.singleton_proportional
#print axioms UniformForest.crossed_minors
#print axioms UniformForest.crossed_cut_geometry
#print axioms UniformForest.crossed_tree_rayleigh_difference
#print axioms UniformForest.crossed_unit_control
