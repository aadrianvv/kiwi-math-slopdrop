import KiwiLean.ClumsyPacking.AuditA4SyncCount

namespace KiwiLean.AuditA4

variable {α β X : Type*}

noncomputable def matchingTwoValuesEquiv {f : α → X} {g : β → X} {u v : X} (huv : u≠v)
    (hf : ∀ a, f a=u ∨ f a=v) :
    {ab : α×β // f ab.1=g ab.2} ≃
      ({a // f a=u} × {b // g b=u}) ⊕ ({a // f a=v} × {b // g b=v}) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro ab
    by_cases h : f ab.val.1=u
    · exact Sum.inl (⟨ab.val.1,h⟩,⟨ab.val.2,ab.prop.symm.trans h⟩)
    · have H := (hf ab.val.1).resolve_left h
      exact Sum.inr (⟨ab.val.1,H⟩,⟨ab.val.2,ab.prop.symm.trans H⟩)
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨(a.val,b.val),a.prop.trans b.prop.symm⟩
    · exact ⟨(a.val,b.val),a.prop.trans b.prop.symm⟩
  · rintro ⟨⟨a,b⟩,h⟩
    by_cases H : f a=u <;> simp [H]
  · rintro (⟨⟨a,ha⟩,⟨b,hb⟩⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩)
    · simp [ha]
    · have H : f a≠u := by rw [ha]; exact huv.symm
      simp [H]

variable {V W : Type*} [Fintype V] [Fintype W] [Fintype X] [DecidableEq X] [AddCommGroup X]

noncomputable def supportDiffs (f : V → X) (g : W → X) : Finset X :=
  Finset.univ.image (fun z : V×W => f z.1-g z.2)

omit [Fintype X] in
theorem mem_supportDiffs {f : V → X} {g : W → X} {z : X} :
    z∈supportDiffs f g ↔ Nonempty (FiberPair f g z) := by
  constructor
  · rintro hz
    obtain ⟨a,_,h⟩ := Finset.mem_image.mp hz
    exact ⟨⟨a,h⟩⟩
  · rintro ⟨a,h⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩

theorem fiber_card_sum (f : V → X) (g : W → X) :
    (∑ z : X, Fintype.card (FiberPair f g z))=Fintype.card V*Fintype.card W := by
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv (fun uv : V×W => f uv.1-g uv.2)),
    Fintype.card_prod]

#print axioms matchingTwoValuesEquiv
#print axioms fiber_card_sum
end KiwiLean.AuditA4
