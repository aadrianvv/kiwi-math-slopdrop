import KiwiLean.R404.Dec24BoundaryFilledRange
import KiwiLean.R404.Dec24GPSBoundaryIntegerPath
/-! Remove even the finite-record provider. The literal boundary-gauge
state of any locally finite coloring exists and the resulting triangular
site-label path is the same one used by the integer GPS input. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set TopologicalSpace Topology GPSQuad GPSClosedCrossing
variable {X Y:Type*} [MetricSpace X] [TopologicalSpace Y]
def mappedBoundaryTest {g:X→Y} (cg:Continuous g) (F:BoundaryTest X) : GPSClosedCrossing.Test Y :=
  ((filled F).toCompacts.map g cg, (marked false F).toCompacts.map g cg, (marked true F).toCompacts.map g cg)
theorem continuous_mappedBoundaryTest (χ:X≃ᵢℂ) {g:X→Y}(cg:Continuous g) : Continuous (mappedBoundaryTest cg) :=
  (cg.compacts_map.comp (NonemptyCompacts.continuous_toCompacts.comp (continuous_filled χ))).prodMk
    ((cg.compacts_map.comp (NonemptyCompacts.continuous_toCompacts.comp (continuous_marked false))).prodMk
     (cg.compacts_map.comp (NonemptyCompacts.continuous_toCompacts.comp (continuous_marked true))))

theorem mappedCrossed_iff [T2Space Y] [CompactSpace Y] {g:X→Y} (hg:IsEmbedding g) (V:Set Y)
    (F:BoundaryTest X) : GPSClosedCrossing.crossed V (mappedBoundaryTest hg.continuous F) ↔ GPSQuad.embeddedCrossed (g ⁻¹' V) F.raw := by
  unfold GPSClosedCrossing.crossed mappedBoundaryTest GPSQuad.embeddedCrossed
  change (∃ K:Compacts Y, IsPreconnected (K:Set Y) ∧ (K:Set Y)⊆V ∧ (K:Set Y)⊆g '' range F.raw.val ∧
    ((K:Set Y) ∩ g '' range (fun t:Horiz=>F.raw.val (horizontalEnd false,t))).Nonempty ∧
    ((K:Set Y) ∩ g '' range (fun t:Horiz=>F.raw.val (horizontalEnd true,t))).Nonempty) ↔ _
  constructor
  · rintro ⟨K,kc,kv,kr,⟨a,ak,ax,afx,ea⟩,b,bk,bx,blx,eb⟩
    have inran : (K:Set Y) ⊆ range g := kr.trans (Set.image_subset_range _ _)
    have E : g '' (g ⁻¹' (K:Set Y)) = K := image_preimage_eq_of_subset inran
    refine ⟨g ⁻¹' (K:Set Y),hg.isInducing.isCompact_preimage' K.isCompact inran,
      hg.isInducing.isPreconnected_image.mp (by rw [E];exact kc),?_,⟨ax,(show g ax∈K from ea.symm ▸ ak),afx⟩,bx,(show g bx∈K from eb.symm ▸ bk),blx⟩
    intro x hx
    refine ⟨?_,kv hx⟩
    obtain ⟨y,hy,e⟩ := kr hx
    exact hg.injective e ▸ hy
  · rintro ⟨K,hk,hc,sub,⟨a,ak,as⟩,b,bk,bs⟩
    exact ⟨⟨g '' K,hk.image hg.continuous⟩,hc.image _ hg.continuous.continuousOn,
      (fun _ ⟨x,hx,e⟩ => e ▸ (sub hx).2),Set.image_mono (fun x hx => (sub hx).1),
      ⟨g a,mem_image_of_mem _ ak,mem_image_of_mem _ as⟩,
      g b,mem_image_of_mem _ bk,mem_image_of_mem _ bs⟩

theorem closed_boundary_coloring [LocallyCompactSpace X] (χ:X≃ᵢℂ) {V:Set X}(v:IsClosed V) :
    IsClosed {F:BoundaryTest X| GPSQuad.embeddedCrossed V F.raw} := by
  let g : X→OnePoint X := (↑)
  have eg : IsEmbedding g := OnePoint.isOpenEmbedding_coe.isEmbedding
  let W := closure (g '' V)
  have eq : g ⁻¹' W = V := (eg.closure_eq_preimage_closure_image V).symm.trans v.closure_eq
  have E : {F:BoundaryTest X|GPSQuad.embeddedCrossed V F.raw}=mappedBoundaryTest eg.continuous ⁻¹' {p|GPSClosedCrossing.crossed W p} := by
    ext F
    have h:=(mappedCrossed_iff eg W F).symm
    rw [eq] at h;exact h
  rw [E]
  exact (GPSClosedCrossing.closed_crossed isClosed_closure).preimage (continuous_mappedBoundaryTest χ _)
#print axioms closed_boundary_coloring
end KiwiLean.R404.GPSBoundary

namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane
open scoped ENNReal
def literalSource : SourceSnapshots where
  encode n w := {
    crossed := {F|GPSQuad.embeddedCrossed (GPSQuad.tiles (tile (n+1:ℕ)) w) F.raw}
    closed := GPSBoundary.closed_boundary_coloring (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv)
      ((exact_local_tiles (by exact_mod_cast Nat.zero_lt_succ n)).closed_tiles w)
    lower := fun h c=>(interior_subset h : GPSQuad.embeddedOrder _ _) _ c }
  physical _ _ _ := Iff.rfl
theorem critical_signed_pair_from_literal_disk_prior [MetrizableSpace Bound]
    {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {U:ℝ→Set Site} {C d:ℝ}
    (J:BoundaryIntegerPathPrior literalSource (fun n=>Clock.weight (U n)) T) (ds:Clock.DiskInput U C d) (t:ℝ) :
    ∃ m:ProbabilityMeasure (State×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i), Tendsto R atTop atTop →
      Tendsto (fun i=>pairOfStates (R i) (rp i) KiwiLean.R398.Arm.critical (nearCriticalProbability t (R i))) atTop (𝓝 m) :=
  critical_signed_pair_from_GPS_boundary_integer_path_at_disk_mask J ds t
#print axioms literalSource
#print axioms critical_signed_pair_from_literal_disk_prior
end KiwiLean.R404.Triangular.DiskThreshold
