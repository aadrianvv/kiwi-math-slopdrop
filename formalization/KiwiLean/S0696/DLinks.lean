module

public import KiwiLean.S0696.Links
public import Mathlib.Tactic.Abel

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D : ℕ}

lemma sum_eq_of_sub_eq_sub_add {G : Type*} [AddCommGroup G] {y b c k : G}
    (h : y - b = (y - c) + k) : c = b + k := by
  have h0 : (y - b) - ((y - c) + k) = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  abel_nf at h0 ⊢
  exact h0

lemma sub_eq_sub_add_of_sum_eq {G : Type*} [AddCommGroup G] {y b c k : G}
    (h : c = b + k) : y - b = (y - c) + k := by
  rw [h]
  abel_nf

lemma coordSum_sub (x y : Fin D → ZMod (2 * D + 1)) :
    coordSum (x - y) = coordSum x - coordSum y := by
  unfold coordSum
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]

def dRoot (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) : Vertex D (2 * D + 1) :=
  ⟨.D, y, hy⟩

def dLinkBVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (i : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) := by
  refine ⟨.B, y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i), ?_⟩
  change coordSum (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) =
    permSum D (2 * D + 1)
  rw [coordSum_sub, hy, coordSum_cycleVec]
  ring

def dLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (j : Fin (deletedGrayVectors D).length) : Vertex D (2 * D + 1) := by
  refine ⟨.A, y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j), ?_⟩
  change coordSum (y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)) = 0
  rw [coordSum_sub, hy, coordSum_cycleSum]
  ring

lemma dRoot_adj_dLinkBVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (i : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (dRoot D y hy) (dLinkBVertex D y hy i) := by
  change ∃ b ∈ deletedModGraySet D,
    y = (y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) + b
  refine ⟨_, mem_deletedModGraySet_index D i, ?_⟩
  abel_nf

lemma dRoot_adj_dLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (j : Fin (deletedGrayVectors D).length) :
    (s0696Graph D).Adj (dRoot D y hy) (dLinkAVertex D y hy j) := by
  change ∃ c ∈ deletedModCycleSumSet D,
    y = (y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)) + c
  refine ⟨_, mem_deletedModCycleSumSet_index D j, ?_⟩
  abel_nf

lemma dLinkBVertex_adj_dLinkAVertex_iff (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    (s0696Graph D).Adj (dLinkBVertex D y hy i) (dLinkAVertex D y hy j) ↔
      i = j ∨ i = next j := by
  constructor
  · intro h
    change ∃ b ∈ deletedModGraySet D,
      y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
        (y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)) + b at h
    obtain ⟨b, hb, heq⟩ := h
    obtain ⟨k, rfl⟩ := mem_deletedModGraySet_iff.mp hb
    have hsum : modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) =
        modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) :=
      sum_eq_of_sub_eq_sub_add heq
    have hu := modCycleSum_unique D hD j _ _
      (exists_permVecMod_cycleVec D i) (exists_permVecMod_cycleVec D k) hsum.symm
    rcases hu with ⟨hi, hk⟩ | ⟨hi, hk⟩
    · exact Or.inl (modCycleVec_injective D hi)
    · exact Or.inr (modCycleVec_injective D hi)
  · rintro (hij | hij)
    · subst i
      change ∃ b ∈ deletedModGraySet D,
        y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) =
          (y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)) + b
      refine ⟨_, mem_deletedModGraySet_index D (next j), ?_⟩
      apply sub_eq_sub_add_of_sum_eq
      simp [cycleSum, modVec_add]
    · subst i
      change ∃ b ∈ deletedModGraySet D,
        y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next j)) =
          (y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j)) + b
      refine ⟨_, mem_deletedModGraySet_index D j, ?_⟩
      apply sub_eq_sub_add_of_sum_eq
      simp [cycleSum, modVec_add, add_comm]

lemma not_adj_dLinkBVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (dLinkBVertex D y hy i) (dLinkBVertex D y hy j) := by
  intro h
  change False at h
  exact h

lemma not_adj_dLinkAVertex (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1))
    (i j : Fin (deletedGrayVectors D).length) :
    ¬(s0696Graph D).Adj (dLinkAVertex D y hy i) (dLinkAVertex D y hy j) := by
  intro h
  change False at h
  exact h

def dLinkMap (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) :
    Fin (deletedGrayVectors D).length ⊕ Fin (deletedGrayVectors D).length →
      (s0696Graph D).neighborSet (dRoot D y hy)
  | .inl i => ⟨dLinkBVertex D y hy i, dRoot_adj_dLinkBVertex D y hy i⟩
  | .inr j => ⟨dLinkAVertex D y hy j, dRoot_adj_dLinkAVertex D y hy j⟩

lemma dLinkMap_injective (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    Function.Injective (dLinkMap D y hy) := by
  rintro (i | i) (j | j) h
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleVec_injective D (sub_right_inj.mp hc)
    subst j
    rfl
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.B = LayerTag.A at ht
    cases ht
  · have ht := congrArg (fun z ↦ z.val.tag) h
    change LayerTag.A = LayerTag.B at ht
    cases ht
  · have hc := congrArg (fun z ↦ z.val.coord) h
    change y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i) =
      y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) at hc
    have hij : i = j := modCycleSum_injective D hD (sub_right_inj.mp hc)
    subst j
    rfl

lemma dLinkMap_surjective (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) :
    Function.Surjective (dLinkMap D y hy) := by
  rintro ⟨⟨tag, z, hz⟩, hv⟩
  cases tag with
  | A =>
    change ∃ c ∈ deletedModCycleSumSet D, y = z + c at hv
    obtain ⟨c, hc, hyz⟩ := hv
    obtain ⟨j, hj⟩ := mem_deletedModCycleSumSet_iff.mp hc
    refine ⟨.inr j, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change y - modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) = z
    rw [← hj] at hyz
    exact sub_eq_iff_eq_add.mpr hyz
  | B =>
    change ∃ b ∈ deletedModGraySet D, y = z + b at hv
    obtain ⟨b, hb, hyz⟩ := hv
    obtain ⟨i, hi⟩ := mem_deletedModGraySet_iff.mp hb
    refine ⟨.inl i, ?_⟩
    apply Subtype.ext
    rw [Vertex.mk.injEq]
    refine ⟨rfl, ?_⟩
    change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) = z
    rw [← hi] at hyz
    exact sub_eq_iff_eq_add.mpr hyz
  | D =>
    change (s0696Graph D).Adj (dRoot D y hy) ⟨.D, z, hz⟩ at hv
    change False at hv
    exact hv.elim

def dLinkIso (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    ALinkGraph (deletedGrayVectors D).length ≃g
      (s0696Graph D).induce ((s0696Graph D).neighborSet (dRoot D y hy)) where
  toEquiv := Equiv.ofBijective (dLinkMap D y hy)
    ⟨dLinkMap_injective D y hy hD, dLinkMap_surjective D y hy⟩
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change (s0696Graph D).Adj (dLinkBVertex D y hy i) (dLinkBVertex D y hy j) ↔ False
      exact ⟨fun h ↦ (not_adj_dLinkBVertex D y hy i j h).elim, fun h ↦ h.elim⟩
    · exact dLinkBVertex_adj_dLinkAVertex_iff D y hy i j hD
    · change (s0696Graph D).Adj (dLinkAVertex D y hy i) (dLinkBVertex D y hy j) ↔
        (j = i ∨ j = next i)
      rw [SimpleGraph.adj_comm]
      exact dLinkBVertex_adj_dLinkAVertex_iff D y hy j i hD
    · change (s0696Graph D).Adj (dLinkAVertex D y hy i) (dLinkAVertex D y hy j) ↔ False
      exact ⟨fun h ↦ (not_adj_dLinkAVertex D y hy i j h).elim, fun h ↦ h.elim⟩

local instance dNeighborDecidableEq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) :
    DecidableEq ((s0696Graph D).neighborSet (dRoot D y hy)) :=
  Classical.decEq _

def actualDLinkWalk (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :=
  SimpleGraph.Walk.map (dLinkIso D y hy hD).toHom
    (aLinkWalk (deletedGrayVectors D).length (two_le_length_deletedGrayVectors D hD))

lemma actualDLinkWalk_isHamiltonianCycle (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (actualDLinkWalk D y hy hD).IsHamiltonianCycle := by
  exact SimpleGraph.Walk.IsHamiltonianCycle.map
    (f := (dLinkIso D y hy hD).toHom) (dLinkIso D y hy hD).toEquiv.bijective
    (aLinkWalk_isHamiltonianCycle _ (two_le_length_deletedGrayVectors D hD))

lemma actualDLinkWalk_length (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    (actualDLinkWalk D y hy hD).length = 2 * (deletedGrayVectors D).length := by
  simp [actualDLinkWalk, length_aLinkWalk]

lemma induced_dNeighborGraph_connected (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (dRoot D y hy))).Connected :=
  (actualDLinkWalk_isHamiltonianCycle D y hy hD).connected

lemma induced_dNeighborGraph_isCycles (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = 2 * permSum D (2 * D + 1)) (hD : 3 ≤ D) :
    ((s0696Graph D).induce ((s0696Graph D).neighborSet (dRoot D y hy))).IsCycles :=
  isCycles_of_graphIso (dLinkIso D y hy hD)
    (isCycles_aLinkGraph (three_le_length_deletedGrayVectors_early D hD))

end

end KiwiLean.S0696
