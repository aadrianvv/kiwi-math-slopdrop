import KiwiLean.R404.DriveReadCouple

/-! Refilling an arbitrary subset of a block costs at most twice
the price of refilling the block itself, even without monotonicity. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem subset_loss (m : MeasurableSet A) (s : U ⊆ V) :
    loss A U ≤ 2*loss A V := by
  let f := fun p : Config × Config => (p.1,refresh U p.1 p.2)
  let μ := pairs.map f
  have a : Measurable f := measurable_fst.prodMk (refresh_preserves U).measurable
  have b : MeasurePreserving f pairs μ := ⟨a,rfl⟩
  let _ : IsProbabilityMeasure μ := ⟨by rw [show μ = pairs.map f by rfl,Measure.map_apply a MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have h : Coupled V μ := by
    refine ⟨⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
    · unfold μ
      rw [Measure.map_map measurable_fst a]
      exact (show MeasurePreserving Prod.fst pairs crit from measurePreserving_fst).map_eq
    · unfold μ
      rw [Measure.map_map measurable_snd a]
      exact (refresh_preserves U).map_eq
    have ms : MeasurableSet {p : Config × Config | EqOn p.1 p.2 Vᶜ} := by
      have eq : {p : Config × Config | EqOn p.1 p.2 Vᶜ} =
          ⋂ i : ↥(Vᶜ : Set Site), {p : Config × Config | p.1 i = p.2 i} := by
        ext p
        simp only [mem_ofPred_eq,mem_iInter]
        exact ⟨fun q i => q i.property,fun q x u => q ⟨x,u⟩⟩
      rw [eq]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((measurable_pi_apply i.val).comp measurable_fst)
        ((measurable_pi_apply i.val).comp measurable_snd)
    apply (ae_map_iff a.aemeasurable ms).mpr
    exact Filter.Eventually.of_forall fun _ _ q => (refresh_out (fun u => q (s u)) _ _).symm
  have me : MeasurableSet (different A) := by
    have x : MeasurableSet (Prod.fst ⁻¹' A : Set (Config × Config)) := measurable_fst m
    have y : MeasurableSet (Prod.snd ⁻¹' A : Set (Config × Config)) := measurable_snd m
    exact (x.diff y).union (y.diff x)
  have eq : f ⁻¹' different A = flips A U := by
    ext p
    simp only [different,flips,errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage,empty,f]
  have z := h.bound m
  rw [← b.measureReal_preimage me.nullMeasurableSet,eq] at z
  exact z

#print axioms subset_loss

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
