import ForestWeightTransfer

namespace UniformForest

abbrev PortPartition := Fin 4 → Fin 4

private def sameBlock (p : PortPartition) (a b : Fin 4) : Bool :=
  p a == p b

private def together (p : PortPartition) (a b c : Fin 4) : Bool :=
  sameBlock p a b && sameBlock p a c

private def pairOnly (p : PortPartition) (a b c d : Fin 4) : Bool :=
  sameBlock p a b && !sameBlock p a c && !sameBlock p a d && !sameBlock p c d

private def twoPairs (p : PortPartition) (a b c d : Fin 4) : Bool :=
  sameBlock p a b && sameBlock p c d && !sameBlock p a c

private def discrete (p : PortPartition) : Bool :=
  (List.finRange 4).all fun a => (List.finRange 4).all fun b => a == b || !sameBlock p a b

abbrev PortMasses := List (PortPartition × ℕ)

private def mass (states : PortMasses) (event : PortPartition → Bool) : ℕ :=
  ((states.filter fun row => event row.1).map Prod.snd).sum

private def threeTerminalTest (states : PortMasses) (a b c : Fin 4) : Prop :=
  mass states (fun _ => true) * (mass states fun p => together p a b c) ^ 2 ≤
    (mass states fun p => sameBlock p a b) *
      (mass states fun p => sameBlock p a c) * (mass states fun p => sameBlock p b c)

private def threeTerminalLower (states : PortMasses) (a b c : Fin 4) : Prop :=
  let ab := mass states fun p => sameBlock p a b && !sameBlock p a c
  let ac := mass states fun p => sameBlock p a c && !sameBlock p a b
  let bc := mass states fun p => sameBlock p b c && !sameBlock p a b
  let free := mass states fun p => !sameBlock p a b && !sameBlock p a c && !sameBlock p b c
  ab * ac + ab * bc + ac * bc ≤ free * (mass states fun p => together p a b c)

private def pairingTest (states : PortMasses) (a b c d : Fin 4) : Prop :=
  mass states discrete * (mass states fun p => twoPairs p a b c d) ≤
    (mass states fun p => pairOnly p a b c d) * (mass states fun p => pairOnly p c d a b)

private def separate (p : PortPartition) (i : Bool) : Bool :=
  if i then !sameBlock p 1 3 else !sameBlock p 0 2

/-- The two edges connect 0 to 2 and 1 to 3. With both chosen, also reject
each of the two complementary pairs of connections that close a cycle. -/
def portsAllow (p : PortPartition) (i j : Bool) : Bool :=
  (!i || separate p false) && (!j || separate p true) &&
    (!(i && j) || (!twoPairs p 0 1 2 3 && !twoPairs p 0 3 1 2))

def portTable (states : PortMasses) (i j : Bool) : ℚ :=
  mass states (fun p => portsAllow p i j)

/-- Replacing each marked edge by a three-edge path. For an absent
original edge, the seven possible subsets split as four without the
marked segment and three with it. -/
private def threeSegmentCount (active selected : Bool) : ℚ :=
  if active then (if selected then 1 else 0) else (if selected then 3 else 4)

def threeSegmentTable (M : MarkTable) : MarkTable := fun i j =>
  threeSegmentCount false i * threeSegmentCount false j * M false false +
  threeSegmentCount false i * threeSegmentCount true j * M false true +
  threeSegmentCount true i * threeSegmentCount false j * M true false +
  threeSegmentCount true i * threeSegmentCount true j * M true true

theorem three_segment_determinant (M : MarkTable) :
    markDet (threeSegmentTable M) = 16 * markDet M := by
  norm_num [markDet, threeSegmentTable, threeSegmentCount]
  ring

/-- Bado's perturbed complete-graph family at a = 1, b = 1/4,
epsilon = 1/8. The integer masses have common scale 16. -/
def boundaryExample : PortMasses :=
  [(![0,0,0,0],27), (![0,0,0,1],9), (![0,0,1,0],9),
   (![0,0,1,1],1), (![0,0,1,2],4), (![0,1,0,0],9),
   (![0,1,0,1],16), (![0,1,0,2],16), (![0,1,1,0],1),
   (![0,1,1,1],9), (![0,1,1,2],4), (![0,1,2,0],4),
   (![0,1,2,1],16), (![0,1,2,2],4), (![0,1,2,3],16)]

private def unperturbedExample : PortMasses :=
  (![0,0,0,0],25) :: boundaryExample.drop 1

private def allDistinct (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem boundary_example_tests :
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      threeTerminalTest boundaryExample a b c) ∧
    (∀ a b c d : Fin 4, allDistinct a b c d →
      pairingTest boundaryExample a b c d) := by
  unfold threeTerminalTest pairingTest allDistinct
  decide +kernel

theorem boundary_example_lower_tests :
    ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      threeTerminalLower boundaryExample a b c := by
  unfold threeTerminalLower
  decide +kernel

theorem boundary_example_table :
    let M := threeSegmentTable (portTable boundaryExample)
    M false false = 2320 ∧ M false true = 2012 ∧ M true false = 2012 ∧
      M true true = 1745 ∧ markDet M = 256 := by
  norm_num [threeSegmentTable, threeSegmentCount, portTable, markDet, mass,
    boundaryExample, portsAllow, separate, sameBlock, twoPairs]

theorem unperturbed_example_table :
    let M := threeSegmentTable (portTable unperturbedExample)
    M false false = 2288 ∧ M false true = 1988 ∧ M true false = 1988 ∧
      M true true = 1727 ∧ markDet M = -768 := by
  norm_num [threeSegmentTable, threeSegmentCount, portTable, markDet, mass,
    boundaryExample, unperturbedExample, portsAllow, separate, sameBlock, twoPairs]

theorem boundary_example_four_terminal_equalities : ∀ a b c d : Fin 4, allDistinct a b c d →
    let w := boundaryExample
    let unit := mass w discrete
    let triple := mass w fun p => together p a b c && !sameBlock p a d
    let ab := mass w fun p => pairOnly p a b c d
    let ac := mass w fun p => pairOnly p a c b d
    let bc := mass w fun p => pairOnly p b c a d
    let cd := mass w fun p => pairOnly p c d a b
    let ab_cd := mass w fun p => twoPairs p a b c d
    unit * triple = ab * ac + ab * bc + ac * bc ∧ unit * ab_cd = ab * cd := by
  unfold allDistinct
  decide +kernel

theorem boundary_example_bado_criterion :
    4 * (1 - (1/4 : ℚ)) ^ 2 * (1/4) ^ 2 -
      (3 * (1/8) - 2 * (1/4)) ^ 2 - 4 * (1/8) ^ 2 * (1 + (1/4)) ^ 2 = 7/256 := by
  norm_num

end UniformForest

#print axioms UniformForest.three_segment_determinant
#print axioms UniformForest.boundary_example_tests
#print axioms UniformForest.boundary_example_lower_tests
#print axioms UniformForest.boundary_example_table
#print axioms UniformForest.unperturbed_example_table
#print axioms UniformForest.boundary_example_four_terminal_equalities
#print axioms UniformForest.boundary_example_bado_criterion
