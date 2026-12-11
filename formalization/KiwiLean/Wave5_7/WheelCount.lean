import KiwiLean.Wave5_7.Forced

namespace KiwiLean.Wave5_7

open SimpleGraph

theorem spokeEdge_injective (d : ℕ) :
    Function.Injective (fun a : Fin (8*d) × Fin d => spokeEdge a.1 a.2) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ h
  by_cases hq : q.val = 0 <;> by_cases hr : r.val = 0
  all_goals simp only [spokeEdge,hq,hr,ite_true,ite_false,spoke,hub,Sym2.eq_iff,
    Sum.inr.injEq,Sum.inr_ne_inl,Sum.inl_ne_inr,and_false,false_and,
    or_false,Prod.mk.injEq,and_true] at h
  · exact Prod.ext h.1 h.2
  · rcases h with ⟨⟨hi,hqr⟩,_⟩ | ⟨⟨_,hqr⟩,⟨_,hrq⟩⟩
    · exact Prod.ext hi hqr
    · have h₁ := congrArg Fin.val hqr
      have h₂ := congrArg Fin.val hrq
      change q.val = r.val - 1 at h₁
      change q.val - 1 = r.val at h₂
      omega

/-- If every opposite rim pair has a connected witness using at most
two spoke lengths, every edge on every spoke is forced. -/
theorem wheel_forced_edge_count {d : ℕ} (hd : 0 < d)
    (H : SimpleGraph (WheelV d)) [Fintype H.edgeSet] (hle : H ≤ wheel d)
    (hOpt : ∀ i : Fin (8*d), ∃ K : SimpleGraph (WheelV d), K ≤ H ∧
      (∃ hfin : Fintype K.edgeSet, (@SimpleGraph.edgeFinset _ K hfin).card ≤ 2*d) ∧
      K.Reachable (rimVertex hd i) (rimVertex hd (opposite i))) :
    8*d*d ≤ H.edgeFinset.card := by
  let f : Fin (8*d) × Fin d → H.edgeSet := fun a => ⟨spokeEdge a.1 a.2, by
    obtain ⟨K,hK,⟨hi,hcard⟩,hr⟩ := hOpt a.1
    let : Fintype K.edgeSet := hi
    apply SimpleGraph.edgeSet_mono hK
    exact rim_pair_forces_spokeEdge hd a.1 a.2 (hK.trans hle) hr hcard⟩
  have H := Fintype.card_le_of_injective f (fun a b h => spokeEdge_injective d (congrArg Subtype.val h))
  simpa [SimpleGraph.edgeFinset] using H

#print axioms wheel_forced_edge_count
end KiwiLean.Wave5_7
