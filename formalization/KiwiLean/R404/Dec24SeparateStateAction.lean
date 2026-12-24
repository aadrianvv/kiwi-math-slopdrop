import KiwiLean.R404.Dec23GPSStateAction
import KiwiLean.R404.Dec24BaireScaleRead
/-! Full-state changes of test coordinates need no a priori assertion
that each individual quad crossing is continuous or has strict lower
approximants. The elementary Baire argument applies after proving the
two separate continuities from the exact hit/miss prescription. -/
noncomputable section
namespace KiwiLean.R404.GPSHereditary
open Set Filter Topology TopologicalSpace
variable {Q P:Type*} [TopologicalSpace Q] [TopologicalSpace P] {r:Q→Q→Prop}
theorem fixed_push_continuous (h:Q≃ₜQ)(ord:∀{a b},r a b → r (h.symm a) (h.symm b)) :
    Continuous (push h ord) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,op,rfl⟩)
  · exact isOpen_miss (h.symm q)
  · have eq:push h ord ⁻¹' hit O= hit (h ⁻¹' O) := by
      ext s
      constructor
      · rintro ⟨q,qo,cq⟩
        exact ⟨h.symm q,by simpa only [mem_preimage,h.apply_symm_apply],cq⟩
      · rintro ⟨q,qo,cq⟩
        exact ⟨h q,qo,by change h.symm (h q)∈s.crossed; rwa [h.symm_apply_apply]⟩
    rw [eq];exact isOpen_hit (op.preimage h.continuous)
theorem orbit_push_continuous (h:P→Q≃ₜQ)(ord:∀p{a b},r a b → r ((h p).symm a) ((h p).symm b))
    (forward:∀q,Continuous (fun p=>h p q))(back:∀q,Continuous (fun p=>(h p).symm q))(s:State r):
    Continuous (fun p=>push (h p) (ord p) s) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,op,rfl⟩)
  · exact s.closed.isOpen_compl.preimage (back q)
  · rw [isOpen_iff_forall_mem_open]
    rintro g ⟨q,qo,cq⟩
    let x := (h g).symm q
    refine ⟨(fun p=>h p x) ⁻¹' O,?_,op.preimage (forward x),?_⟩
    · rintro p hp
      exact ⟨h p x,hp,by change (h p).symm (h p x)∈s.crossed; rwa [(h p).symm_apply_apply]⟩
    · change h g ((h g).symm q)∈O; rwa [(h g).apply_symm_apply]
#print axioms fixed_push_continuous
#print axioms orbit_push_continuous
end KiwiLean.R404.GPSHereditary
