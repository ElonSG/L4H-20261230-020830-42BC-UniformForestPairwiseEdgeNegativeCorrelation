import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

namespace UniformForest

variable {V : Type*} {G : SimpleGraph V}

private theorem reachable_with_edge {a b u v : V} (hab : a ≠ b) :
    (G ⊔ edge a b).Reachable u v ↔
      G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨
        (G.Reachable u b ∧ G.Reachable a v) := by
  constructor
  · rw [reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact Or.inl .rfl
    | @tail x y _ hxy ih =>
      rcases (sup_adj _ _ _ _).mp hxy with hxy | hxy
      · rcases ih with huv | ⟨hua, hbx⟩ | ⟨hub, hax⟩
        · exact Or.inl (huv.trans hxy.reachable)
        · exact Or.inr (Or.inl ⟨hua, hbx.trans hxy.reachable⟩)
        · exact Or.inr (Or.inr ⟨hub, hax.trans hxy.reachable⟩)
      · rcases ((edge_adj ..).mp hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hua | ⟨hua, _⟩ | ⟨hub, _⟩
          · exact Or.inr (Or.inl ⟨hua, .rfl⟩)
          · exact Or.inr (Or.inl ⟨hua, .rfl⟩)
          · exact Or.inl hub
        · rcases ih with hub | ⟨hua, _⟩ | ⟨hub, _⟩
          · exact Or.inr (Or.inr ⟨hub, .rfl⟩)
          · exact Or.inl hua
          · exact Or.inr (Or.inr ⟨hub, .rfl⟩)
  · have hEdge : (G ⊔ edge a b).Reachable a b := by
      exact (sup_adj _ _ _ _ |>.mpr <| Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)).reachable
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h.mono le_sup_left
    · exact (h₁.mono le_sup_left).trans (hEdge.trans (h₂.mono le_sup_left))
    · exact (h₁.mono le_sup_left).trans (hEdge.symm.trans (h₂.mono le_sup_left))

variable {side : V → Bool}

private theorem reach_same_side (hSide : ∀ ⦃u v⦄, G.Adj u v → side u = side v)
    {u v : V} (h : G.Reachable u v) : side u = side v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (hSide ha)

private theorem acyclic_add_fresh_edge {a b : V} (hab : a ≠ b) (hAdj : ¬G.Adj a b) :
    (G ⊔ edge a b).IsAcyclic ↔ G.IsAcyclic ∧ ¬G.Reachable a b := by
  simp [isAcyclic_sup_fromEdgeSet_iff, hab, hAdj]

private theorem crossing_ne {u v : V} (hu : side u = false) (hv : side v = true) :
    u ≠ v := fun h => Bool.false_ne_true (hu.symm.trans (h ▸ hv))

private theorem nothing_crosses
    (hSide : ∀ ⦃u v⦄, G.Adj u v → side u = side v)
    {u v : V} (hu : side u = false) (hv : side v = true) : ¬G.Reachable u v :=
  fun h => Bool.false_ne_true (hu.symm.trans ((reach_same_side hSide h).trans hv))

private theorem crossing_adj_only {a b x y : V}
    (ha : side a = false) (hy : side y = true)
    (hne : a ≠ x ∨ b ≠ y) : ¬(edge a b).Adj x y := by
  rintro h
  rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp at hne
  · exact crossing_ne ha hy rfl

/-- When all interior edges stay on their side, two crossing edges make a
cycle exactly when both pairs of endpoints are already connected. -/
theorem two_crossing_edges {a b x y : V}
    (hSide : ∀ ⦃u v⦄, G.Adj u v → side u = side v)
    (ha : side a = false) (hb : side b = true)
    (hx : side x = false) (hy : side y = true)
    (hne : a ≠ x ∨ b ≠ y) (hG : G.IsAcyclic) :
    (G ⊔ edge a b ⊔ edge x y).IsAcyclic ↔ ¬(G.Reachable x a ∧ G.Reachable b y) := by
  have cross := @nothing_crosses V G side hSide
  have hAdj : ¬(G ⊔ edge a b).Adj x y := by
    exact fun h => ((sup_adj ..).mp h).elim
      (fun h => cross hx hy h.reachable) (crossing_adj_only ha hy hne)
  rw [acyclic_add_fresh_edge (crossing_ne hx hy) hAdj, reachable_with_edge (crossing_ne ha hb)]
  simp [hG.sup_edge_of_not_reachable (cross ha hb), cross hx hy, cross hx hb]

/-- For three distinct crossing edges, acyclicity is determined exactly by
the three pairs of endpoint checks in the unchanged interiors. -/
theorem three_crossing_edges {a b x y c d : V}
    (hSide : ∀ ⦃u v⦄, G.Adj u v → side u = side v)
    (ha : side a = false) (hb : side b = true)
    (hx : side x = false) (hy : side y = true)
    (hc : side c = false) (hd : side d = true)
    (h₁₂ : a ≠ x ∨ b ≠ y) (h₁₃ : a ≠ c ∨ b ≠ d)
    (h₂₃ : x ≠ c ∨ y ≠ d) (hG : G.IsAcyclic) :
    (G ⊔ edge a b ⊔ edge x y ⊔ edge c d).IsAcyclic ↔
      ¬(G.Reachable x a ∧ G.Reachable b y) ∧
        ¬(G.Reachable c a ∧ G.Reachable b d) ∧
        ¬(G.Reachable c x ∧ G.Reachable y d) := by
  have cross := @nothing_crosses V G side hSide
  have hAdj : ¬(G ⊔ edge a b ⊔ edge x y).Adj c d := by
    exact fun h => ((sup_adj ..).mp h).elim
      (fun h => ((sup_adj ..).mp h).elim
        (fun h => cross hc hd h.reachable) (crossing_adj_only ha hd h₁₃))
      (crossing_adj_only hx hd h₂₃)
  rw [acyclic_add_fresh_edge (crossing_ne hc hd) hAdj,
    two_crossing_edges hSide ha hb hx hy h₁₂ hG, reachable_with_edge (crossing_ne hx hy)]
  simp only [reachable_with_edge (crossing_ne ha hb)]
  have not_bx : ¬G.Reachable b x := fun h => cross hx hb h.symm
  have not_ya : ¬G.Reachable y a := fun h => cross ha hy h.symm
  simp [cross hc hd, cross hc hb, cross hc hy, cross hx hd, cross hx hb,
    cross ha hd, not_bx, not_ya]
  tauto

end UniformForest

#print axioms UniformForest.two_crossing_edges
#print axioms UniformForest.three_crossing_edges
