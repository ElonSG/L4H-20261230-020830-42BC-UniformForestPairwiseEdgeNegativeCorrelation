import Target

open SimpleGraph Set
open scoped Sym2

namespace UniformForest

private def containing {V : Type} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    Set (Set (Sym2 V)) :=
  {T | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ S ⊆ T}

private theorem insert_bridge_acyclic {V : Type} {G : SimpleGraph V}
    {e : Sym2 V} (he : G.IsBridge e)
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet)
    (hA : (fromEdgeSet T).IsAcyclic) (hNot : e ∉ T) :
    (fromEdgeSet (insert e T)).IsAcyclic := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hLe : fromEdgeSet T ≤ G.deleteEdges {s(u,v)} := by
      intro x y hxy
      rw [fromEdgeSet_adj] at hxy
      refine deleteEdges_adj.mpr ⟨hT hxy.1, ?_⟩
      rintro h
      exact hNot ((mem_singleton_iff.mp h) ▸ hxy.1)
    have hNotReach : ¬ (fromEdgeSet T).Reachable u v :=
      fun h => (isBridge_iff.mp he) (h.mono hLe)
    rw [← singleton_union, fromEdgeSet_union, sup_comm]
    exact hA.sup_edge_of_not_reachable hNotReach

/-- For any specified edge set excluding a bridge, toggling the bridge
partitions its forests into two equinumerous classes. -/
theorem bridge_counts {V : Type} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hBridge : G.IsBridge e)
    {S : Set (Sym2 V)} (hes : e ∉ S) :
    gardenCount G S = 2 * gardenCount G (insert e S) ∧
      gardenCount G (insert e S) = gardenCount (G.deleteEdges {e}) S := by
  classical
  let B := containing G (insert e S)
  let A := {T ∈ containing G S | e ∉ T}
  have hUnion : containing G S = A ∪ B := by
    ext T
    change (T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ S ⊆ T) ↔
      (T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ S ⊆ T) ∧ e ∉ T ∨
        T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ insert e S ⊆ T
    rw [insert_subset_iff]
    tauto
  have hDis : Disjoint A B := by
    refine disjoint_left.mpr fun T hA hB => hA.2 ?_
    exact hB.2.2 (mem_insert _ _)
  have hEq : A.ncard = B.ncard := by
    refine ncard_congr (fun T _ => insert e T) ?_ ?_ ?_
    · intro T hT
      exact ⟨insert_subset_iff.mpr ⟨he,hT.1.1⟩,
        insert_bridge_acyclic hBridge hT.1.1 hT.1.2.1 hT.2,
        insert_subset_iff.mpr ⟨mem_insert _ _, hT.1.2.2.trans (subset_insert _ _)⟩⟩
    · intro T U hT hU hEq
      have h := congrArg (fun S : Set (Sym2 V) => S \ {e}) hEq
      simpa [insert_sdiff_singleton_comm, hT.2, hU.2] using h
    · intro T hT
      have hT' := insert_subset_iff.mp hT.2.2
      refine ⟨T \ {e}, ⟨⟨sdiff_subset.trans hT.1,
        hT.2.1.anti (fromEdgeSet_mono sdiff_subset), ?_⟩, by simp⟩, ?_⟩
      · exact subset_sdiff.mpr ⟨hT'.2, disjoint_singleton_right.mpr hes⟩
      · rw [insert_sdiff_singleton, insert_eq_of_mem hT'.1]
  have hDeleted : containing (G.deleteEdges {e}) S = A := by
    ext T
    change (T ⊆ (G.deleteEdges {e}).edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ S ⊆ T) ↔
      (T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ S ⊆ T) ∧ e ∉ T
    rw [edgeSet_deleteEdges, subset_sdiff, disjoint_singleton_right]
    tauto
  change (containing G S).ncard = 2 * B.ncard ∧
      B.ncard = (containing (G.deleteEdges {e}) S).ncard
  rw [hDeleted, hUnion, ncard_union_eq hDis, hEq, two_mul]
  exact ⟨rfl, rfl⟩

theorem bridge_doubles {V : Type} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hBridge : G.IsBridge e)
    {S : Set (Sym2 V)} (hes : e ∉ S) :
    gardenCount G S = 2 * gardenCount G (insert e S) :=
  (bridge_counts he hBridge hes).1

/-- A bridge is independent of each other edge under the frozen uniform
forest count. -/
theorem bridge_pair_equality {V : Type} [Fintype V] {G : SimpleGraph V}
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hBridge : G.IsBridge e) (hne : e ≠ f) :
    gardenCount G {e,f} * gardenCount G ∅ = gardenCount G {e} * gardenCount G {f} := by
  rw [bridge_doubles he hBridge (notMem_empty e),
    bridge_doubles he hBridge (notMem_singleton_iff.mpr hne)]
  simp only [insert_empty_eq]
  ac_rfl

/-- Deleting an unrelated bridge preserves the exact negative-correlation
inequality for the two marked edges. -/
theorem bridge_delete_preserves_comparison {V : Type} [Fintype V] {G : SimpleGraph V}
    {e f b : Sym2 V} (hb : b ∈ G.edgeSet) (hBridge : G.IsBridge b)
    (hbe : b ≠ e) (hbf : b ≠ f) :
    gardenCount G {e,f} * gardenCount G ∅ ≤ gardenCount G {e} * gardenCount G {f} ↔
      gardenCount (G.deleteEdges {b}) {e,f} * gardenCount (G.deleteEdges {b}) ∅ ≤
        gardenCount (G.deleteEdges {b}) {e} * gardenCount (G.deleteEdges {b}) {f} := by
  have h {S : Set (Sym2 V)} (hS : b ∉ S) :
      gardenCount G S = 2 * gardenCount (G.deleteEdges {b}) S := by
    rw [← (bridge_counts hb hBridge hS).2]
    exact bridge_doubles hb hBridge hS
  have hPair : b ∉ ({e,f} : Set (Sym2 V)) := by simpa using ⟨hbe,hbf⟩
  rw [h hPair, h (notMem_empty b), h (notMem_singleton_iff.mpr hbe),
    h (notMem_singleton_iff.mpr hbf)]
  simp only [mul_mul_mul_comm, Nat.reduceMul]
  omega

end UniformForest

#print axioms UniformForest.bridge_pair_equality
#print axioms UniformForest.bridge_delete_preserves_comparison
