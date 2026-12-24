import KiwiLean.R404.Dec23UniformLocalUpperCore
import KiwiLean.R404.Dec23JointFisherAtScale
import KiwiLean.R404.Dec23PhysicalVolumeFourier
import KiwiLean.R404.Dec23UniformFrozenPaths
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! A simultaneous upper estimate for *all* near-critical parameter and cardinality
choices. There is no upper cutoff on n. No scaling limit for the signed/unsigned
cardinality measure or convergence of any parameter path is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open RectangleCrossing
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem uniform_local_upper_of_actual_geometry {Λ a q k U:ℝ} (Λ0:0≤Λ)
    (G:JointFisherGeometry Λ 1 a q k U) (j:ℕ) {u:ℝ} (hu:0<u): UniformLocalUpper Λ j u:=by
  let S (R:ℝ):Set (Icc (0:ℝ) 1 × ℕ):={w| |(w.1:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) ∧ ⌊R^volumeExponent*u⌋₊≤w.2}
  let score R (w:Icc (0:ℝ) 1 × ℕ):=
    R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass w.1) w.2|
  have non:∀ᶠ R:ℝ in atTop,(S R).Nonempty:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact ⟨(critical,⌊R^volumeExponent*u⌋₊),by
      change |(critical:ℝ)-critical|≤_ ∧ _
      rw [sub_self,abs_zero]
      exact ⟨mul_nonneg Λ0 (Real.rpow_nonneg hR.le _),le_rfl⟩⟩
  have sides : ∀ s:ℕ,0<s→CrosscutTwoSides s := fun _ hs r=>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have choices (f:ℝ→Icc (0:ℝ) 1 × ℕ) (hf:∀ᶠ R:ℝ in atTop,f R∈S R):
      ∃B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop,score R (f R)≤B:=by
    let p:=fun R=>(f R).1
    have near:∀ᶠ R:ℝ in atTop,|(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)):=hf.mono (fun _ hw=>hw.1)
    obtain ⟨B,B0,H⟩:=physical_fisher_upper_volume simpleOuterFaceBoundary sides p (G.fisher near) j hu
    refine ⟨B,B0,?_⟩
    filter_upwards [H,hf] with R alln fr
    exact alln (f R).2 fr.2
  obtain ⟨B,B0,H⟩:=uniform_bound_of_all_frozen_choices (critical,0) S score non choices
  refine ⟨B,B0,?_⟩
  filter_upwards [H] with R hR p near n hn
  exact hR (p,n) ⟨near,hn⟩

#print axioms uniform_local_upper_of_actual_geometry
end KiwiLean.R404.Triangular
end
