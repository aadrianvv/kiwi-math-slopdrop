import AFEquality.BlaschkeSelection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex

/-! Hausdorff compactness for the actual iid functional. No regularity of the
boundary of the sample event is needed. A single enclosing ball cuts off the
integration; the null set is the union of pullbacks of the convex *body's*
frontier only. Original Kiwi draft, using pinned XTT Blaschke/continuity. -/
namespace KiwiLean.S0004.Global
open AFEquality Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section

abbrev Plan := Space 2
abbrev PlanBody := Body 2

def tupleSet {d n : ℕ} (T : Set (Space d)) : Set (Fin n→Space d) := univ.pi (fun _=>T)

lemma mem_tupleSet {d n : ℕ} (T : Set (Space d)) (p : Fin n→Space d) :
    p∈tupleSet T ↔ ∀ i,p i∈T := by simp [tupleSet,Set.mem_pi]

/-- The window R affects neither samples nor positions of any body contained
in that window. Outside the window it merely supplies an integrable envelope. -/
def windowMass {d n : ℕ} (R : ℝ) (E : Set (Fin n→Space d)) (K : Body d) : ℝ :=
  ∫ p in tupleSet (Metric.closedBall 0 R), (E ∩ tupleSet (K : Set (Space d))).indicator 1 p

lemma tupleSet_measurable {d n : ℕ} {S : Set (Space d)} (hS : MeasurableSet S) :
    MeasurableSet (tupleSet (n:=n) S) := MeasurableSet.univ_pi (fun _=>hS)

/-- The compact-window measure evaluates the genuine cylinder truncation of E. -/
lemma windowMass_eq {d n : ℕ} {R : ℝ} (E : Set (Fin n→Space d)) (hE : MeasurableSet E)
    (K : Body d) (hK : (K : Set (Space d))⊆closedBall 0 R) :
    windowMass R E K = volume.real (E ∩ tupleSet (K : Set (Space d))) := by
  let A:=E∩tupleSet (K : Set (Space d))
  let W:=tupleSet (n:=n) (closedBall (0 : Space d) R)
  have ma : MeasurableSet A := hE.inter (tupleSet_measurable K.isClosed.measurableSet)
  have aw : A⊆W := by
    intro p hp; exact (mem_tupleSet _ _).mpr fun i=>hK ((mem_tupleSet _ _).mp hp.2 i)
  change ∫ p in W,A.indicator (1 : (Fin n→Space d)→ℝ) p = volume.real A
  simp only [integral_indicator_one ma,measureReal_def,Measure.restrict_apply ma,inter_eq_left.mpr aw]

private lemma eventually_mem_iff_of_not_boundary {d : ℕ} (K : Body d) {x : Space d}
    (hx : x∉frontier (K : Set (Space d))) : ∀ᶠ L in 𝓝 K,(x∈L ↔ x∈K) := by
  by_cases hm : x∈K
  · have hi : x∈interior (K : Set _) := by by_contra hn; exact hx ⟨subset_closure hm,hn⟩
    filter_upwards [AFEquality.eventually_mem_of_interior hi] with L hL
    simp [hm,hL]
  · have hs : IsOpen {L : Body d | x∉L} := (AFEquality.isClosed_bodies_containing x).isOpen_compl
    filter_upwards [hs.mem_nhds hm] with L hL
    simp [hm,show x∉L from hL]

/-- Normalized iid conditional probability is therefore Hausdorff continuous
on each fixed-positive-volume class, for an arbitrary measurable event E. -/
theorem continuous_windowMass {d n : ℕ} (R : ℝ) (E : Set (Fin n→Space d)) (hE : MeasurableSet E) :
    Continuous (windowMass R E) := by
  classical
  rw [continuous_iff_continuousAt]
  intro K
  let W:=tupleSet (n:=n) (closedBall (0:Space d) R)
  let μ : Measure (Fin n→Space d):=volume.restrict W
  have hw : IsCompact W:=isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  let _ : IsFiniteMeasure μ := ⟨by simpa [μ] using hw.measure_lt_top (μ:=volume)⟩
  let f (L : Body d) := (E∩tupleSet (n:=n) (L:Set (Space d))).indicator (1 : (Fin n→Space d)→ℝ)
  change Tendsto (fun L=>∫ p,f L p ∂μ) (𝓝 K) (𝓝 (∫ p,f K p ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun L=>(measurable_one.indicator (hE.inter (tupleSet_measurable L.isClosed.measurableSet))).aestronglyMeasurable
  · refine ⟨1,.of_forall fun L=>.of_forall fun p=>?_⟩
    by_cases h:p∈E∩tupleSet (L:Set (Space d)) <;> simp [f,h]
  · have hv : ∀ᵐ z : Space d ∂volume,z∉frontier (K:Set (Space d)) :=
      compl_mem_ae_iff.mpr (K.convex.addHaar_frontier volume)
    have hp : ∀ᵐ p : Fin n→Space d ∂μ, ∀ i,p i∉frontier (K:Set (Space d)) := by
      apply ae_restrict_of_ae
      apply ae_all_iff.mpr
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=> (volume:Measure (Space d))) (i:=i)).eventually hv
    filter_upwards [hp] with p hp
    have H := Filter.eventually_all.mpr fun i => eventually_mem_iff_of_not_boundary K (hp i)
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with L hL
    have eq : p∈tupleSet (L:Set (Space d)) ↔ p∈tupleSet (K:Set (Space d)) := by
      rw [mem_tupleSet,mem_tupleSet]; exact forall_congr' hL
    by_cases h:p∈E∩tupleSet (K:Set (Space d))
    · have h':p∈E∩tupleSet (L:Set (Space d)):=⟨h.1,eq.mpr h.2⟩; simp [f,h,h']
    · have h':p∉E∩tupleSet (L:Set (Space d)):=fun h'=>h ⟨h'.1,eq.mp h'.2⟩; simp [f,h,h']

/-- A fixed-area family in an enclosing disk is already compact. No maximal
triangle, affine selection, or separating-body theorem is required. -/
def compactClass (R A : ℝ) : Set PlanBody := {K | (K:Set Plan)⊆closedBall 0 R} ∩ {K | bodyVolume K=A}

theorem isCompact_class (R A : ℝ) : IsCompact (compactClass R A) :=
  (isCompact_bodies_subset (isCompact_closedBall (0:Plan) R)).inter_right
    (isClosed_eq (continuous_bodyVolume 2) continuous_const)

def trueSampleMass {n : ℕ} (E : Set (Fin n→Plan)) (K : PlanBody) : ℝ :=
  volume.real (E∩tupleSet (K:Set Plan))

/-- Maximize the actual, non-cutoff event mass over every body of the same
area in the common enclosing disk. Division by A^n is common and positive. -/
theorem compact_maximizer {n : ℕ} (R : ℝ) (K : PlanBody) (hK : (K:Set Plan)⊆closedBall 0 R)
    (E : Set (Fin n→Plan)) (hE : MeasurableSet E) :
    ∃ L∈compactClass R (bodyVolume K), ∀ M∈compactClass R (bodyVolume K),trueSampleMass E M≤trueSampleMass E L := by
  let C:=compactClass R (bodyVolume K)
  have hn : C.Nonempty:=⟨K,hK,rfl⟩
  obtain ⟨L,hL,hmax⟩:=(isCompact_class R (bodyVolume K)).exists_isMaxOn hn (continuous_windowMass R E hE).continuousOn
  refine ⟨L,hL,fun M hM=>?_⟩
  simp only [trueSampleMass]
  rw [←windowMass_eq E hE M hM.1,←windowMass_eq E hE L hL.1]
  exact hmax hM

/-- A compact convex body invariant under every origin-line reflection is the
entire disk, not just a set that is almost everywhere radial. -/
theorem radial_body_is_disk (K : PlanBody)
    (hr : ∀ (u p : Plan),p∈K→(ℝ ∙ u)ᗮ.reflection p∈K) :
    ∃ R : ℝ,0≤R ∧ (K:Set Plan)=closedBall 0 R := by
  obtain ⟨v,hv,hm⟩:=K.isCompact.exists_isMaxOn K.nonempty continuous_norm.continuousOn
  refine ⟨‖v‖,norm_nonneg _,subset_antisymm (fun p hp=>mem_closedBall_zero_iff.mpr (hm hp)) ?_⟩
  rw [←convexHull_sphere_eq_closedBall (0:Plan) (norm_nonneg v)]
  apply convexHull_min _ K.convex
  intro p hp
  have e : ‖v‖=‖p‖:=(mem_sphere_zero_iff_norm.mp hp).symm
  change p∈K
  simpa only [Submodule.reflection_sub e] using hr (v-p) v hv

#print axioms compact_maximizer
#print axioms radial_body_is_disk
end
end KiwiLean.S0004.Global
