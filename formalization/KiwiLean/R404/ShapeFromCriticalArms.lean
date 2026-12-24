import KiwiLean.R404.Dec24ShapeCompanionFromPrinted
import KiwiLean.R404.ProfileFromCriticalArms

/-! # The shape companion with the same critical inputs as the scalar profile

One cofinal family of cutoffs provides the moving marked ratios and
the diagonal estimate. Only the one-dimensional local limit is used
for the denominator and conditional radius bound. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory
open OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock RectangleCrossing
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem shape_companion_from_ordinary_sources
    {ε ρ G B b c d C : ℝ} {D : ℝ → Set Site} {free : Bool}
    (ep : 0<ε) (eh : ε<1/2)
    (family : ∀ e : ℝ, 0<e → e<1/2 → ∃ q g η : ℝ, PublishedStrips e q g η)
    (upper : PublishedUpperProduct ε ρ G free) (hG : 0<G)
    (decay : PublishedMinorityRectangle ε B b) (hB : 0<B) (hb : 0<b) (hρ : 0<ρ)
    (oneWord : PublishedOneWord) (hc : 0<c) (hd : 0<d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : Sharp (fun R => annularWeight (D R)) c)
    (sharp1 : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    (cofinal : ∀ (lam : ℝ) (paths : Bool → NearCriticalSpatialPath lam),
      ∀ L : ℝ, ∃ K ≥ L, ∀ (m : ℕ), 0<m → ∀ y : Fin m → ℝ×ℝ,
        spatialInterior K y → SpatialEq6Inputs paths K y) :
    ∃ Q : ShapeParameter → ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q := by
  obtain ⟨q,g,γ,strips⟩ := family ε ep eh
  have sharp := center_from_physical_annuli (disk_domains_of_boundary_circles circles) hc sharp4
  have amp := length_amplification_from_strips family
  obtain ⟨_,F,_,_,_,cont,pos,_,_,_,_,weight,_,_⟩ :=
    nearCritical_profile_from_ordinary_sources ep eh family upper hG decay hB hb hρ oneWord hc hd
      circles sharp4 sharp1 cofinal
  have llt := scalar_of_ranked_leading cont pos weight
  obtain ⟨_,_,⟨A₁,B₁,c₁,hA₁,hB₁,hc₁,rad⟩,fisher⟩ := ordinary_suppliers_from_nolin
    ep eh family upper hG decay hB hb hρ oneWord hc hd circles sharp4 sharp1
  have sides (s : ℕ) (hs : 0 < s) : CrosscutTwoSides s := fun r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have cut (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam) (L : ℝ) :
      ∃ K ≥ L, GoodSpatialCutoff P K := by
    obtain ⟨K,hK,eq⟩ := cofinal lam P L
    exact ⟨K,hK,goodSpatialCutoff_of_eq6 strips amp oneWord hd sharp sharp1 P K eq⟩
  have tail (Λ u v : ℝ) (hΛ : 0 ≤ Λ) (hu : 0 < u) (hv : 0 < v) : CompactRadiusTail Λ u v := by
    obtain ⟨C,hC,H⟩ := compact_radius_from_published_and_scalar strips amp oneWord
      (show 0 < Λ+1 by linarith) hd hu hv sharp sharp1 llt
    refine ⟨C,hC,?_⟩
    filter_upwards [H] with R hR p hp n hlo hhi K hK
    exact hR p (hp.trans (le_add_of_nonneg_right zero_le_one)) n hlo hhi K hK
  have kernel := shapeKernel_from_compact_tail_and_marked_atoms llt
  have familyTail (t : ShapeParameter) : CompactRadiusTail (|t.1|+1) (t.2.val/2) (t.2.val+1) :=
    tail _ _ _ (by positivity) (half_pos t.2.property) (add_pos t.2.property zero_lt_one)
  suffices ∃ Q : ShapeParameter → ProbabilityMeasure ShapeSpace,
      Continuous Q ∧ (∀ t, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))) ∧
      ∀ t, ∀ᵐ μ : ShapeSpace ∂(Q t:Measure ShapeSpace),
        μ.mass=Real.toNNReal t.2.val ∧ (∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0) ∧
        ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 by
    obtain ⟨Q,cQ,common,good⟩ := this
    have atoms (t : ShapeParameter) : ∀ᵐ μ : ShapeSpace ∂(Q t:Measure ShapeSpace),
        ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 := (good t).mono fun _ hm => hm.2.2
    exact ⟨Q,⟨cQ,common,good,tail,natural_profile_from_shape_family llt
      (fun Λ hΛ => tail Λ 1 1 hΛ.le zero_lt_one zero_lt_one) Q cQ common atoms⟩⟩
  apply kernel familyTail
  · intro t m a
    apply marked_exact_ratios_from_ordinary llt t.2.property sides (fisher t.1) _
      (fun i => (a i).val) (fun i => (a i).property)
    intro P
    exact ⟨_,spatialFiniteTailBound_of_published_inputs P hA₁ hB₁ hc₁
      (fun j => Eventually.of_forall (fun R => rad ((P j).p R))),cut t.1 P,
      fun j => windowShellEstimates_from_ordinary (P j) (fisher t.1 (P j))⟩
  · intro t k
    exact diagonal_tests_from_cutoff_estimates k
      (ShapeMicroscopic.diagonal_reference_estimates llt t.2.property sides (fisher t.1) (cut t.1)
        (fun P => windowShellEstimates_from_ordinary P (fisher t.1 P)) k)

variable {Z T : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem shape_companion_from_critical_arms :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧
    ∀ {ε c d η : ℝ} {h : Z ≃ₜ Bound}, 0 < ε → ε ≤ e → 0 < c → 0 < d →
    Sharp (fun R => Clock.weight (Clock.diskExit R)) c →
    0 < η → KiwiLean.R398.Arm.DiskPrefactor d η →
    ArmMenger.CriticalPaperLimits ArmMenger.centerDisk → Nolin.Gates.GateLower ε →
    Published98 h (fun n => Clock.weight (Clock.diskExit n)) T →
    ∃ Q : ShapeParameter → ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q := by
  obtain ⟨e,pe,he,input⟩ := ordinary_inputs_from_critical_arms (Z := Z) (T := T)
  refine ⟨e,pe,he,?_⟩
  intro ε c d η h ep le hc hd sharp hη disk paper gate path
  obtain ⟨family,⟨G,Gp,upper⟩,decay,oneWord,cofinal⟩ :=
    input ep le hc hd sharp hη disk paper gate path
  exact shape_companion_from_ordinary_sources ep (le.trans_lt he) family upper Gp decay
    (Real.exp_pos _) (by norm_num) one_pos oneWord hc hd canonical_boundary_circles
    (canonical_annular_sharp sharp) (disk.limit hη) cofinal

#print axioms shape_companion_from_ordinary_sources
#print axioms shape_companion_from_critical_arms
end KiwiLean.R404.Triangular.Shape
end
