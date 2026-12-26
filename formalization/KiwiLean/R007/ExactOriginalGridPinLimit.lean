import KiwiLean.R007.ExactOrientedPhysicalRecords
import KiwiLean.R007.ExactPairedIsoRecord
import Mathlib.Topology.Order.Lattice
/-! Genuine finite-grid row/column comparisons on both prescribed
partition sizes have a Gaussian probability limit. Finite comparison
boundaries are null even when their joint covariance is singular. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {j:ℕ}[Nonempty (Fin j)]

def gridMinimum (d:Fin j→ℝ)(v:RecordSpace j×RecordSpace j):ℝ:=
  univ.inf' univ_nonempty (fun i=>v.1 i+v.2 i+d i)
theorem gridMinimum_cont (d:Fin j→ℝ):Continuous (gridMinimum d):=by
  apply Continuous.finset_inf'_apply univ_nonempty
  intro i _
  let proj:RecordSpace j→L[ℝ]ℝ:=PiLp.proj 2 _ i
  exact (((proj.continuous.comp continuous_fst).add (proj.continuous.comp continuous_snd)).add continuous_const)
theorem min_eq_iInf (f:Fin j→ℝ):(univ:Finset (Fin j)).inf' univ_nonempty f=⨅i,f i:=by
  apply le_antisymm
  · apply le_ciInf;intro i;exact Finset.inf'_le _ (mem_univ i)
  · apply Finset.le_inf';intro i _;exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
def gridEvent (d:Fin j→ℝ):Set (RecordSpace j×RecordSpace j):=(gridMinimum d) ⁻¹' Ici 0
theorem gridEvent_meas (d:Fin j→ℝ):MeasurableSet (gridEvent d):=
  (gridMinimum_cont d).measurable measurableSet_Ici

namespace RankedIncoming
variable {a:ℝ}{Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
theorem true_two_grid_no_atom (p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq p ab).ξ)(hy:z true= -(y.seq p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:Fin j→ℝ){α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    (((x.seq p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2))) {v|gridMinimum d v=0}=0:=by
  intro U V
  let K:=fun w=>(isoShapeRecord p ab.le J false z U w,isoShapeRecord p ab.le J true z V w)
  have m:Measurable K:=(isoShape_meas ..).prodMk (isoShape_meas ..)
  rw [←two_gaussian_pinned_records p ab x y J law z hx hy U V]
  change (μ.map K) ((gridMinimum d) ⁻¹' {(0:ℝ)})=0
  rw [Measure.map_apply m ((gridMinimum_cont d).measurable (measurableSet_singleton (0:ℝ)))]
  have N:=actual_pinned_finite_minimum p ab J law s (fun i=>(F i:ℝ→ℝ)) (fun i=>(F i).continuous) pos lower z d 0
  let target:=fun w=>⨅i,pinnedTest J (truePin p ab.le) (fun i=>criterion p ab.le (s i) (F i) (F i).continuous) z d w i
  have E:∀ᵐ w ∂μ,gridMinimum d (K w)=target w:=by
    filter_upwards [oriented_shared_read p ab.le J s F z d] with w hw
    rw [gridMinimum,min_eq_iInf]
    exact iInf_congr (fun i=>hw i)
  refine le_antisymm ?_ bot_le
  calc _≤μ {w|target w=0}:=by
           apply measure_mono_ae;filter_upwards [E] with w hw
           intro h;rw [←hw];exact h
       _=0:=N

theorem true_two_grid_null (p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq p ab).ξ)(hy:z true= -(y.seq p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:Fin j→ℝ){α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    (((x.seq p ab).gaussianRecord (cmVec fun i=>(U i).1) (cmVec fun i=>(U i).2)).prod
      ((y.seq p ab).gaussianRecord (cmVec fun i=>(V i).1) (cmVec fun i=>(V i).2))) (frontier (gridEvent d))=0:=by
  intro U V
  have sub:frontier (gridEvent d) ⊆ (gridMinimum d) ⁻¹' {(0:ℝ)}:=by
    simpa only[gridEvent,frontier_Ici] using (gridMinimum_cont d).frontier_preimage_subset (Ici (0:ℝ))
  exact measure_mono_null sub (true_two_grid_no_atom p ab x y J law z hx hy s F d pos lower)

theorem original_mesh_two_pin_limit (p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    (z:Bool→ℝ)(hx:z false= -(x.seq p ab).ξ)(hy:z true= -(y.seq p ab).ξ)
    (s:Fin j→Bool)(F:Fin j→C(ℝ,ℝ))(d:Fin j→ℝ){α:ℝ}(pos:0<α)(lower:∀i u,u∈Icc a SideCLT.b→α≤F i u):
    let X:=x.seq p ab;let Y:=y.seq p ab
    let U:=fun i=>orientedPart false (s i) (F i);let V:=fun i=>orientedPart true (s i) (F i)
    let A:=cmVec fun i=>(U i).1;let B:=cmVec fun i=>(U i).2
    let C:=cmVec fun i=>(V i).1;let D:=cmVec fun i=>(V i).2
    let Q:=fun k=>Prod.map (X.physicalRecord A B k) (Y.physicalRecord C D k)
    Tendsto (fun k=>SideCLT.originalScale k^2*((X.law k).prod (Y.law k)).real
      (((lateFiber (w:=x.w k) k (x.low k))×ˢ(lateFiber (w:=y.w k) k (y.low k)))∩(Q k) ⁻¹' gridEvent d))
      atTop (𝓝 (areaDensity (areaCoeff a SideCLT.b) X.ξ*areaDensity (areaCoeff a SideCLT.b) Y.ξ*
        ((X.gaussianRecord A B).prod (Y.gaussianRecord C D)).real (gridEvent d))):=by
  intro X Y U V A B C D Q
  have N:=true_two_grid_null p ab x y J law z hx hy s F d pos lower
  apply (X.joint_pinned_continuity_set Y SideCLT.temperature_large A B C D (cmVec_cont _) (cmVec_cont _)
    (cmVec_cont _) (cmVec_cont _) (gridEvent d) (gridEvent_meas d) N).congr'
  filter_upwards [x.pin_eventually p ab,y.pin_eventually p ab] with k hk hl
  rw [hk,hl];rfl

#print axioms true_two_grid_null
#print axioms original_mesh_two_pin_limit
end RankedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge


