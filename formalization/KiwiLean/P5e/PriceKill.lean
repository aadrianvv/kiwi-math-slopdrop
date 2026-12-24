import KiwiLean.P5e.PriceMean

/-! Exhaust the open safe set by compact regions. Every surviving
path is eventually paid at time 1. Every path meeting a zero of f is
paid at most 1/(n+1), once the outer norm cutoff exceeds its range. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E]

def safe (f : E → ℝ) (n : ℕ) (z : E) : Prop :=
  ((n:ℝ)+1)⁻¹ < f z ∧ ‖z‖ < (n:ℝ)+1

structure Exhaust (f : E → ℝ) (x : ℝ → E) (σ : ℕ → ℝ) : Prop where
  stop : ∀ n, σ n ∈ Icc (0:ℝ) 1
  before : ∀ n, ∀ t ∈ Ico (0:ℝ) (σ n), safe f n (x t)
  after : ∀ n, σ n < 1 → ¬safe f n (x (σ n))

theorem Exhaust.limit {f : E → ℝ} {x : ℝ → E} {σ : ℕ → ℝ} (h : Exhaust f x σ)
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hx : Continuous x) :
    Tendsto (fun n ↦ f (x (σ n))) atTop
      (𝓝 (if ∀ t ∈ Icc (0:ℝ) 1, 0 < f (x t) then f (x 1) else 0)) := by
  have hI : (Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn hI hx.norm.continuousOn
  have hu : ∀ᶠ n : ℕ in atTop, ‖x (σ n)‖ < (n:ℝ)+1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x s‖)]
      with n h'
    exact (hs (h.stop n)).trans_lt (h'.trans (lt_add_one _))
  have hl : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_succ] using
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  split
  next hg =>
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn hI (hf.comp hx).continuousOn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu,hl.eventually (gt_mem_nhds (hg t ht))] with n hn' hn''
    have he : σ n = 1 := (h.stop n).2.eq_or_lt.resolve_right
      (fun hh ↦ h.after n hh ⟨hn''.trans_le (hm (h.stop n)),hn'⟩)
    rw [he]
  next hg =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hl (Eventually.of_forall (fun n ↦ hn _)) ?_
    filter_upwards [hu] with n hn'
    by_contra! h'
    have he : σ n = 1 := (h.stop n).2.eq_or_lt.resolve_right
      (fun hh ↦ h.after n hh ⟨h',hn'⟩)
    apply hg
    intro t ht
    rcases ht.2.eq_or_lt with ht'|ht'
    · rw [ht',← he]
      exact lt_trans (by positivity) h'
    · exact lt_trans (by positivity) (h.before n t ⟨ht.1,by rwa [he]⟩).1

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ → E} {σ : ℕ → Ω → ℝ} {f : E → ℝ} {M : Ω → ℝ}
    {δ : ℕ → ℝ} {G : ℕ → Measure E} [∀ N, IsProbabilityMeasure (G N)]

theorem killed_mean (h : ∀ n, LocalMean P X (σ n) f (δ n) G)
    (he : ∀ ω, Exhaust f (X ω) (fun n ↦ σ n ω))
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hd : ∀ n, 0 < δ n)
    (hi : Integrable M P) (hb : ∀ ω, ∀ t ∈ Icc (0:ℝ) 1, ‖f (X ω t)‖ ≤ M ω)
    (hx : ∀ ω, Continuous (X ω))
    (hm : ∀ n, Measurable (fun ω ↦ X ω (σ n ω)))
    {S : Set Ω} (hs : MeasurableSet S) (hS : ∀ ω, ω ∈ S ↔ ∀ t ∈ Icc (0:ℝ) 1, 0 < f (X ω t)) :
    (∫ ω in S, f (X ω 1) ∂P) = ∫ ω, f (X ω 0) ∂P := by
  let F := fun (n : ℕ) ω ↦ f (X ω (σ n ω))
  have hu (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ M ω :=
    ae_of_all _ (fun ω ↦ hb ω _ ((h n).stop ω))
  have hl (ω : Ω) : Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (S.indicator (fun ω ↦ f (X ω 1)) ω)) := by
    simpa only [Set.indicator,hS ω,F] using (he ω).limit hf hn (hx ω)
  rw [← integral_indicator hs]
  have hh := tendsto_integral_of_dominated_convergence (F := F)
    (f := S.indicator (fun ω ↦ f (X ω 1))) M
    (fun n ↦ (hf.measurable.comp (hm n)).aestronglyMeasurable) hi hu (ae_of_all _ hl)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun n ↦
    (stopped_mean (h n) hf hi hb hx (hd n)).symm))

#print axioms killed_mean
end
end KiwiLean.P5e.Cone.Mesh
