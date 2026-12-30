import Mathlib.Tactic.Ring

namespace UniformForest

/-- Rows record whether the first mark occurs and columns record whether
the second event occurs. -/
def determinant (M : Bool → Bool → ℤ) : ℤ :=
  M false false * M true true - M false true * M true false

/-- A table for each side records mark membership and terminal
connectivity. The join excludes the case where both sides connect the terminals. -/
def twoTerminalJoin (A B : Bool → Bool → ℤ) (i j : Bool) : ℤ :=
  A i false * B j false + A i true * B j false + A i false * B j true

/-- Adding a terminal edge is possible precisely on the disconnected side. -/
def terminalEdgeTable (A : Bool → Bool → ℤ) (i j : Bool) : ℤ :=
  if j then A i false else A i false + A i true

theorem two_terminal_determinant (A B : Bool → Bool → ℤ) :
    determinant (twoTerminalJoin A B) = -(determinant A * determinant B) := by
  unfold determinant twoTerminalJoin
  ring

theorem terminal_edge_determinant (A : Bool → Bool → ℤ) :
    determinant (terminalEdgeTable A) = -determinant A := by
  simp only [determinant, terminalEdgeTable, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem two_terminal_cross_nonpositive (A B : Bool → Bool → ℤ)
    (hA : determinant (terminalEdgeTable A) ≤ 0)
    (hB : determinant (terminalEdgeTable B) ≤ 0) :
    determinant (twoTerminalJoin A B) ≤ 0 := by
  rw [two_terminal_determinant, neg_nonpos]
  rw [terminal_edge_determinant, neg_nonpos] at hA hB
  exact Int.mul_nonneg hA hB

/-- The count form of the correlation test is the sign of the table determinant. -/
theorem marginal_difference (M : Bool → Bool → ℤ) :
    (M false false + M false true + M true false + M true true) * M true true -
      (M true false + M true true) * (M false true + M true true) = determinant M := by
  unfold determinant
  ring

private def markedPath (hasEdge connects : Bool) : ℤ :=
  if connects then if hasEdge then 1 else 0 else if hasEdge then 1 else 2

/-- Two length-two paths form a square. The two marks can be disjoint. -/
theorem square_table :
    twoTerminalJoin markedPath markedPath false false = 4 ∧
      twoTerminalJoin markedPath markedPath false true = 4 ∧
      twoTerminalJoin markedPath markedPath true false = 4 ∧
      twoTerminalJoin markedPath markedPath true true = 3 ∧
      determinant (twoTerminalJoin markedPath markedPath) = -4 := by decide

end UniformForest

#print axioms UniformForest.two_terminal_cross_nonpositive
#print axioms UniformForest.square_table
