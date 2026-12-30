import ForestWeightTransfer

namespace UniformForest

/-- For a five-edge path, count subgraphs of the fixed connectivity
type and selected-segment membership. -/
private def segmentCount (segment : Fin 5) (active selected : Bool) : ℕ :=
  (Finset.univ.powerset.filter fun s =>
    decide (s = Finset.univ) = active ∧ decide (segment ∈ s) = selected).card

private theorem segment_count :
    ∀ (segment : Fin 5) (active selected : Bool),
      segmentCount segment active selected =
        (if active then (if selected then 1 else 0) else (if selected then 15 else 16)) := by
  decide

/-- Every forest of the original graph lifts by independent choices
of subsets on the two subdivision paths. -/
def fiveSegmentTable (M : MarkTable) (a b : Fin 5) (i j : Bool) : ℚ :=
  segmentCount a false i * segmentCount b false j * M false false +
  segmentCount a false i * segmentCount b true j * M false true +
  segmentCount a true i * segmentCount b false j * M true false +
  segmentCount a true i * segmentCount b true j * M true true

theorem five_segment_determinant (M : MarkTable) (a b : Fin 5) :
    markDet (fiveSegmentTable M a b) = 256 * markDet M := by
  norm_num [markDet, fiveSegmentTable, segment_count]
  ring

theorem five_segment_same_sign (M : MarkTable) (a b : Fin 5) :
    markDet (fiveSegmentTable M a b) ≤ 0 ↔ markDet M ≤ 0 := by
  rw [five_segment_determinant]
  constructor <;> intro h <;> linarith

private def square : MarkTable
  | false, false => 4
  | false, true => 4
  | true, false => 4
  | true, true => 3

theorem five_segment_square_table :
    let M := fiveSegmentTable square 1 1
    M false false = 1024 ∧ M false true = 1024 ∧
      M true false = 1024 ∧ M true true = 1023 := by
  norm_num [fiveSegmentTable, segment_count, square]

end UniformForest

#print axioms UniformForest.five_segment_determinant
#print axioms UniformForest.five_segment_same_sign
