import KiwiLean.R404.Dec24FullEmbeddedTileState
/-! Raw physical crossings on a locally finite tiling automatically
give a continuous configuration-state map for the Schramm--Smirnov
hit/miss topology, irrespective of how the source quad metric
parametrizes its interiors. There is no imported measurability prior. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace Topology GPSHereditary
variable {E X ι : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {R:E→E→Prop} {T:ι→Set X}

private theorem finite_bits_open {J:Set ι} (fj : J.Finite) {A:Set (ι→Bool)}
    (determined : ∀ a b, EqOn a b J → (a∈A ↔ b∈A)) : IsOpen A := by
  let : Finite J := fj.to_subtype
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  let N := ⋂ j:J, (fun x:ι→Bool=>x j.val) ⁻¹' ({a j.val}:Set Bool)
  have on_ : IsOpen N := isOpen_iInter_of_finite fun j=>(isOpen_discrete _).preimage (continuous_apply j.val)
  refine ⟨N,?_,on_,mem_iInter.mpr (fun _=>rfl)⟩
  intro b hb
  exact (determined b a (fun j hj=>mem_iInter.mp hb (⟨j,hj⟩:J))).mpr ha

theorem continuous_any_physical_record (h : LocalTiles T) (rep:E→EmbeddedTest X)
    (s : (ι→Bool)→State R)
    (read : ∀ w q, q∈(s w).crossed ↔ embeddedCrossed (tiles T w) (rep q)) :
    Continuous s := by
  have bit (q:E) : IsOpen {w | q∈(s w).crossed} ∧ IsOpen {w | q∉(s w).crossed} := by
    let J := {i | (range (rep q).val ∩ T i).Nonempty}
    have fin : J.Finite := h.finite _ (isCompact_range (rep q).val.continuous)
    have agree (a b : ι→Bool) (eq : EqOn a b J) : q∈(s a).crossed ↔ q∈(s b).crossed :=
      (read a q).trans ((embedded_tile_reads (rep q) eq).trans (read b q).symm)
    exact ⟨finite_bits_open fin agree,finite_bits_open fin (fun a b e=>not_congr (agree a b e))⟩
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,_,rfl⟩)
  · exact (bit q).2
  · rw [isOpen_iff_forall_mem_open]
    rintro a ⟨q,qo,c⟩
    exact ⟨_,(fun _ hc=>⟨q,qo,hc⟩),(bit q).1,c⟩
#print axioms continuous_any_physical_record
end KiwiLean.R404.GPSQuad
