import KiwiLean.S0005.ConeNull

/-! # Independent displacement rules out repeated wedge records -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K d : ℝ} {P : Ω → PathSpace × PathSpace} {G : Ω → ℂ}

theorem levels_null (m : Measurable P)
    (fixed : ∀ x : ℝ, x ≠ 0 → ∀ᵐ ω ∂μ, x ∉ levels K (P ω).2) :
    ∀ᵐ p ∂μ.map P, volume (levels K p.2) = 0 := by
  have ms : MeasurableSet {q : (PathSpace × PathSpace) × ℝ | q.2 ∉ levels K q.1.2} :=
    ((measurable_fst.snd.prodMk measurable_snd) (levels_closed K).measurableSet).compl
  have e : ∀ᵐ p ∂μ.map P, ∀ᵐ x ∂volume, x ∉ levels K p.2 := by
    apply (Measure.ae_ae_comm ms).mpr
    have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hx
    have q : MeasurableSet {p : PathSpace × PathSpace | x ∉ levels K p.2} :=
      ((measurable_snd.prodMk (measurable_const (a:=x))) (levels_closed K).measurableSet).compl
    exact (ae_map_iff m.aemeasurable q).mpr (fixed x hx)
  filter_upwards [e] with p hp
  simpa only [ae_iff,not_not,ofPred_mem_eq] using hp

theorem no_collision (hk : 0 ≤ K) (hd : 0 < d)
    (m : Measurable P) (g : Measurable G) (l : HasLaw G (planeNormal d) μ)
    (i : IndepFun P G μ)
    (fixed : ∀ x : ℝ, x ≠ 0 → ∀ᵐ ω ∂μ, x ∉ levels K (P ω).2) :
    ∀ᵐ ω ∂μ, ¬ collision K (P ω) (G ω) := by
  have law := i.map_prod_eq_prod_map_map m.aemeasurable g.aemeasurable
  rw [l.map_eq] at law
  have z : ∀ᵐ q ∂(μ.map P).prod (planeNormal d), ¬ collision K q.1 q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (collision_closed K).measurableSet.compl).mpr
    filter_upwards [levels_null m fixed] with p hp
    rw [ae_iff]
    simpa only [not_not] using collision_null hk hd hp
  rw [← law] at z
  exact ae_of_ae_map (m.prodMk g).aemeasurable z

#print axioms no_collision
end KiwiLean.S0005.Ends
