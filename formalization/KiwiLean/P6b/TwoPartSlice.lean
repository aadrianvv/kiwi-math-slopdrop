import KiwiLean.P6b.TwoPartProjection
import KiwiLean.P6b.SpreadAssigned
import KiwiLean.P6b.InducedParts

/-! Select any prescribed number of isolate-to-core edges and remove
just their distinct core endpoints. A split equivalence keeps both the
factorial bookkeeping and the returned graph synchronized. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Finset
open scoped Classical
noncomputable section

variable {V X W A I J : Type}

def refineSplit (e : X ⊕ A ≃ V) (u : W ⊕ I ≃ X) : W ⊕ (A ⊕ I) ≃ V :=
  (Equiv.sumCongr (Equiv.refl W) (Equiv.sumComm A I)).trans
    ((Equiv.sumAssoc W I A).symm.trans ((Equiv.sumCongr u (Equiv.refl A)).trans e))

theorem restored_card [Fintype W] [Fintype I] [Fintype X] (u : W ⊕ I ≃ X) :
    Fintype.card W + Fintype.card I = Fintype.card X := by
  simpa only [Fintype.card_sum] using Fintype.card_congr u

theorem restored_parts [Fintype W] [Fintype I] [Fintype X] [DecidableEq J]
    (u : W ⊕ I ≃ X) (f : X → J) :
    restore (f ∘ returned u) (fun j ↦ (colorPart (f ∘ baseMap u) j).card) =
      fun j ↦ (colorPart f j).card := by
  funext j
  have H := u.sum_comp (fun x ↦ if f x = j then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type] at H
  have hpart (Y : Type) [Fintype Y] (p : Y → J) :
      (colorPart p j).card = ∑ y, if p y = j then (1:ℕ) else 0 := by
    refine Eq.trans ?_ (show (univ.filter (fun y ↦ p y = j)).card =
        ∑ y, if p y = j then (1:ℕ) else 0 by rw [sum_boole,Nat.cast_id])
    apply congrArg Finset.card
    ext y
    simp [colorPart]
  have hass : assigned (f ∘ returned u) j =
      ∑ i, if f (returned u i) = j then (1:ℕ) else 0 := by
    simp only [assigned,sum_boole,Nat.cast_id,Function.comp_apply]
  rw [restore,hpart,hpart,hass]
  exact H

def mixedGraph (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V) : SimpleGraph (A ⊕ I) :=
  completeBipartiteGraph A I ⊓ G.comap (returned e)

theorem mixed_left (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V) (a b : A) :
    ¬ (mixedGraph G e).Adj (.inl a) (.inl b) := by
  intro h
  simpa [completeBipartiteGraph_adj] using h.1

theorem mixed_right (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V) (i j : I) :
    ¬ (mixedGraph G e).Adj (.inr i) (.inr j) := by
  intro h
  simpa [completeBipartiteGraph_adj] using h.1

def mixedEdges [Fintype X] [Fintype A] (G : SimpleGraph V) (e : X ⊕ A ≃ V) :=
  univ.filter (fun z : A × X ↦ G.Adj (returned e z.1) (baseMap e z.2))

theorem select_mixed [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (G : SimpleGraph V) (e : X ⊕ A ≃ V) {h : ℕ} (he : h ≤ (mixedEdges G e).card) :
    ∃ T : Finset X, T.card ≤ h ∧
      ∃ u : {x : X // x ∉ T} ⊕ Fin T.card ≃ X,
        h ≤ (mixedGraph G (refineSplit e u)).edgeFinset.card := by
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq he
  let T := S.image Prod.snd
  let v : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  let W := {x : X // x ∉ T}
  let u : W ⊕ Fin T.card ≃ X :=
    (Equiv.sumComm W (Fin T.card)).trans
      ((Equiv.sumCongr v.symm (Equiv.refl W)).trans (Equiv.sumCompl (fun x ↦ x ∈ T)))
  refine ⟨T,le_trans card_image_le hcard.le,u,?_⟩
  let F := mixedGraph G (refineSplit e u)
  let pt : ↥S → ↥T := fun z ↦ ⟨z.val.2,mem_image.mpr ⟨z.val,z.property,rfl⟩⟩
  let a := fun z : ↥S ↦ (Sum.inl z.val.1 : A ⊕ Fin T.card)
  let i := fun z : ↥S ↦ (Sum.inr (v (pt z)) : A ⊕ Fin T.card)
  have hedge (z : ↥S) : F.Adj (a z) (i z) := by
    refine ⟨?_,?_⟩
    · simp [completeBipartiteGraph_adj,a,i]
    · have hpt : returned u (v (pt z)) = z.val.2 := by
        change (v.symm (v (pt z))).val = z.val.2
        rw [v.symm_apply_apply]
      change G.Adj (returned e z.val.1) (baseMap e (returned u (v (pt z))))
      rw [hpt]
      exact (mem_filter.mp (hS z.property)).2
  let E : ↥S → ↥F.edgeFinset := fun z ↦ ⟨s(a z,i z),F.mem_edgeFinset.mpr (hedge z)⟩
  have hinj : Function.Injective E := by
    intro z z' hz
    have H : s(a z,i z) = s(a z',i z') := congrArg Subtype.val hz
    rcases Sym2.eq_iff.mp H with h|h
    · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1)
        (congrArg Subtype.val (v.injective (Sum.inr.inj h.2))))
    · cases h.1
  have H := Fintype.card_le_of_injective E hinj
  rw [Fintype.card_coe,Fintype.card_coe,hcard] at H
  exact H

#print axioms restored_parts
#print axioms select_mixed
end
end KiwiLean.P6b.TwoPart
