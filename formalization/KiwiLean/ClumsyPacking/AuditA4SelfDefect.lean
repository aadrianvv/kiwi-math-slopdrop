import KiwiLean.ClumsyPacking.AuditA4StepWords

namespace KiwiLean.AuditA4
open SimpleGraph

variable {V W X : Type*} [AddCommGroup X]

noncomputable def somePath {A : SimpleGraph V} (h : A.Connected) (u v : V) : A.Path u v := by
  classical
  exact ⟨(h u v).some.bypass,(h u v).some.bypass_isPath⟩

theorem selfDefect_forces_cross_disconnected
    (C : SimpleGraph W) (hC : C.IsTree) (g : W → X) (hg : Function.Injective g)
    (z : X) (hz : Nonempty (FiberPair g g z)) (hD : ¬(syncGraph C C g g z).Connected) :
    ∃ c₀ c₁ : W, g c₁-g c₀ ≠ 0 ∧
      ∀ {T : Type} (A : SimpleGraph T) (_hA : A.IsTree) (f : T → X) (_hf : Function.Injective f)
        (a₀ a₁ : T), f a₁-f a₀=g c₁-g c₀ →
          ∃ w : X, Nonempty (FiberPair f g w) ∧ ¬(syncGraph A C f g w).Connected := by
  obtain ⟨u,v,hnr⟩ : ∃ u v : FiberPair g g z, ¬(syncGraph C C g g z).Reachable u v := by
    by_contra! h
    apply hD
    exact {preconnected := h, nonempty := hz}
  let p := somePath hC.connected u.val.1 v.val.1
  let q := somePath hC.connected u.val.2 v.val.2
  have H := sync_reachable_iff_tree_words hC.isAcyclic hC.isAcyclic g g hg hg u v p q
  have Hne : stepWord g p.val≠stepWord g q.val := fun e => hnr (H.mpr e)
  have Hstep := equal_steps u.prop v.prop
  have Hpos : g v.val.1-g u.val.1 ≠ 0 := by
    intro he
    have Huv : v=u := fiberPair_fst_injective hg (hg (sub_eq_zero.mp he))
    exact hnr (Huv.symm ▸ ⟨Walk.nil⟩)
  refine ⟨u.val.1,v.val.1,Hpos,?_⟩
  intro T A hA f hf a₀ a₁ hstep
  let r := somePath hA.connected a₀ a₁
  by_cases Hr : stepWord f r.val=stepWord g p.val
  · have Hr' : stepWord f r.val≠stepWord g q.val := fun h => Hne (Hr.symm.trans h)
    let w := f a₀-g u.val.2
    let x : FiberPair f g w := ⟨(a₀,u.val.2),rfl⟩
    let y : FiberPair f g w := ⟨(a₁,v.val.2),equal_differences (hstep.trans Hstep)⟩
    refine ⟨w,⟨x⟩,?_⟩
    intro h
    exact Hr' ((sync_reachable_iff_tree_words hA.isAcyclic hC.isAcyclic f g hf hg x y r q).mp (h x y))
  · let w := f a₀-g u.val.1
    let x : FiberPair f g w := ⟨(a₀,u.val.1),rfl⟩
    let y : FiberPair f g w := ⟨(a₁,v.val.1),equal_differences hstep⟩
    refine ⟨w,⟨x⟩,?_⟩
    intro h
    exact Hr ((sync_reachable_iff_tree_words hA.isAcyclic hC.isAcyclic f g hf hg x y r p).mp (h x y))

#print axioms selfDefect_forces_cross_disconnected
end KiwiLean.AuditA4
