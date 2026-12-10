import KiwiLean.Wave5_6PoleSupport.ContinuationOnDisc

open scoped ENNReal NNReal Topology
open Filter FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
namespace KiwiLean.Wave5_6

theorem actual_reciprocal_meromorphic_germ_pole {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (F : ℂ → ℂ) (hF : ∀ z, MeromorphicAt F z)
    (hGerm : F =ᶠ[𝓝 0] (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum) :
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ period ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
      meromorphicOrderAt F (canonicalPhase d*((R:ℝ):ℂ)) < 0 := by
  let G := toMeromorphicNFOn F (Set.univ : Set ℂ)
  have hFOn : MeromorphicOn F Set.univ := fun z _ => hF z
  have hGN : ∀ z, MeromorphicNFAt G z := fun z =>
    meromorphicNFOn_toMeromorphicNFOn F Set.univ (Set.mem_univ z)
  have hF0 : AnalyticAt ℂ F 0 :=
    (reciprocal_germ_exists σ).analyticAt.congr hGerm.symm
  have heq : G =ᶠ[𝓝 0] toMeromorphicNFAt F 0 :=
    toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hFOn (Set.mem_univ 0)
  rw [toMeromorphicNFAt_eq_self.mpr hF0.meromorphicNFAt] at heq
  obtain ⟨R,hR,hB,hQR,hPole⟩ :=
    actual_pole_from_meromorphic_germ σ d hd rule period hper growth G hGN
      (heq.trans hGerm)
  refine ⟨R,hR,hB,hQR,?_⟩
  change meromorphicOrderAt (toMeromorphicNFOn F Set.univ) _ < 0 at hPole
  rwa [meromorphicOrderAt_toMeromorphicNFOn hFOn (Set.mem_univ _)] at hPole

/-- Positive radius and negative meromorphic order of the actual
reciprocal. The only continuation premise here is a meromorphic
continuation of the actual avoidance EGF at zero, the content of
Ehrenborg's theorem for the pure avoidance weight. -/
theorem actual_pole_from_avoidance_continuation {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (G : ℂ → ℂ) (hG : ∀ z, MeromorphicAt G z)
    (hGerm : G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF (σ:=σ))).sum) :
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ period ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
      meromorphicOrderAt (fun z => (G z)⁻¹) (canonicalPhase d*((R:ℝ):ℂ)) < 0 := by
  let F (z : ℂ) := (G z)⁻¹
  have hFM (z : ℂ) : MeromorphicAt F z := (hG z).inv
  have hFG : F =ᶠ[𝓝 0] (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum := by
    have H : {z : ℂ | ‖z‖ < 1/2} ∈ 𝓝 (0:ℂ) := by
      simpa only [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1/2:ℝ))
    filter_upwards [H,hGerm] with z hz hEq
    change (G z)⁻¹ = _
    rw [hEq, inverse_germ_matches σ z hz]
  exact actual_reciprocal_meromorphic_germ_pole σ d hd rule period hper growth F hFM hFG

#print axioms actual_pole_from_avoidance_continuation
end KiwiLean.Wave5_6
