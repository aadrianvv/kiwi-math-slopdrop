import KiwiLean.R404.Dec23JointFisherAtScale
import KiwiLean.R404.Dec23SpatialFromMacroLaws
import KiwiLean.R404.Dec23OutsideFromRawRectangles
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! Native Fisher estimates at all original radii. No rescaling of
p or shell cutoff is left in either reference law or window law. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem fisherGeometry_of_ClockWindow {c η E K lam:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (P:NearCriticalSpatialPath lam):FisherGeometry P.p:=by
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 (|lam|+1) (by positivity)
  obtain ⟨a,q,t,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (by positivity) J1 (show (0:ℝ)<1 by norm_num) raw
  exact G.fisher ((P.rounded (fun _:Fin 1=>(0:ℝ×ℝ))).parameter_window_eventually)

/-- The nonspatial suppliers and all local Fourier controls for every path.
Only the common cutoff disk decisions and the large-scale sub/supercritical
crossing decay are outside this finite physical bootstrap. -/
theorem profile_suppliers_from_small_four_window {c η E K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (macroLaw:CofinalMacroDiskLaws) (tails:OffCriticalCrossingDecay):
    JointSpatialFourierInputs ∧ ReferenceFourierInputs ∧ ReferenceRectangleInputs ∧ PositiveRecordInputs:=by
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 1 (by norm_num)
  have pos:=positive_records_from_uniform_four_boxes hc hη disk J1 raw
  obtain ⟨rect,A,B,h,A0,B0,hp,outside⟩:=outside_suppliers_of_four_and_crossings hc hη disk J1 raw tails
  have cuts:=good_spatial_cutoffs_from_macro_and_four hc hη disk Ep K1 win macroLaw
  have sides : ∀ s : ℕ, 0<s → CrosscutTwoSides s := fun _ hs r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have geo:=fun (lam:ℝ) (P:NearCriticalSpatialPath lam)=>fisherGeometry_of_ClockWindow hc hη disk Ep K1 win P
  refine ⟨?_,?_,rect,pos⟩
  · intro lam P
    exact ⟨A,B,h,A0,B0,hp,fun j=>Eventually.of_forall (fun R=>outside ((P j).p R)),cuts lam P,
      fun j=>exact_window_shells_of_geometry simpleOuterFaceBoundary sides (P j) (geo lam (P j))⟩
  exact exact_reference_fourier_of_geometry simpleOuterFaceBoundary sides
    (fun s _=>geo s (constantNearCriticalPath s))

#print axioms JointFisherGeometry.fisher
#print axioms profile_suppliers_from_small_four_window
end KiwiLean.R404.Triangular
