import KiwiLean.P5d.GainErrors
import KiwiLean.P5d.GainRound
import KiwiLean.P5d.ClipMass
import KiwiLean.P5d.ReturnMass

/-! Discharge the finite lower certificates for any nondegenerate
covariance in dimension at least two. Only the upper comparison uses
the limiting cell-count closed sets; the strict lower transfer itself
uses the open finite-mesh gap events. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Gain
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d m k : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {U : VectorD d →L[ℝ] ℝ} {C : ℝ}

theorem gain_budget (hB : BrownianMesh X (P : Measure Ω) B)
    (hu : GaussianLine (unitLaw B) U)
    (hr : Ready d (traceVariance X (P : Measure Ω)) (variance U (unitLaw B)) C (m+1) k)
    (hm : m+1 = 2^k)
    (hb : ∀ e f : ℝ, 0 ≤ e →
      e ≤ (2^k:ℝ)*(d*(2*exp (traceVariance X (P : Measure Ω)/2-6*k))) →
      f ≤ clipCost (unitLaw B) U * exp (-6*k) →
      ((2^k:ℝ)*f + 2*e + (2^k:ℝ)*(1/2:ℝ)^(4*k))*(2^k:ℝ) ≤ 1 ∧
      2*e + (2^k:ℝ)*(3/4:ℝ)^(4*k) < 1/8) :
    let u := noise (m+1:ℕ) k
    let e := (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m u)
    let f := ((unitLaw B).map (shear (shift k))).real (clip U (threshold k))ᶜ
    (((m:ℝ)+1)*f + 2*e + ((m:ℝ)+1)*(1/2:ℝ)^(4*k))*((m:ℝ)+1) ≤ 1 ∧
      2*e + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < 1/8 := by
  have hk := hr.pos
  have hs : 0 < shift k := by unfold shift; positivity
  have ha : 0 < noise (m+1:ℕ) k := by unfold noise; positivity
  have he := hB.endpoint_tail m ha
  have hm' : (m:ℝ)+1 = 2^k := by exact_mod_cast hm
  have hn : Real.sqrt (m+1:ℕ) * noise (m+1:ℕ) k / 2 = 6*k := by
    unfold noise
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  rw [hn,hm'] at he
  have hf := hu.mass (T := threshold k) hB.unit_centered hs.le hr.small hr.product
  rw [show -(threshold k)/2 = -6*k by unfold threshold; ring] at hf
  have hh := hb _ _ measureReal_nonneg he hf
  rw [← hm'] at hh
  exact hh

theorem WalkIID.gain_with_noise (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∀ᶠ k : ℕ in atTop, ∃ (m K : ℕ) (u : ℝ), m+1 = 2^k ∧ 0 < K ∧ 0 < u ∧
      2*traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*u^2 ∧
      1/16 + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < gapSurplus B m K u ∧
      a B k ≤ 33*(k:ℝ)^14*K ∧ u = noise (m+1:ℕ) k := by
  have hfull := hB.unit_full hf
  obtain ⟨U,hu⟩ := hB.unit_centered.line hfull (by omega)
  have hv : 0 < variance U (unitLaw B) := by
    apply hfull
    intro hz
    have hh := hu.unit
    rw [hz] at hh
    exact zero_ne_one (show (0:ℝ) = 1 from hh)
  obtain ⟨C,_,hret⟩ := hB.return_bound hf hd
  filter_upwards [ready d (traceVariance X (P : Measure Ω)) _ C hv,
    errors (clipCost (unitLaw B) U) (traceVariance X (P : Measure Ω)) d] with k hr hb
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m+1 = 2^k :=
    ⟨2^k-1,Nat.sub_add_cancel (show 0 < (2:ℕ)^k by positivity)⟩
  specialize hr (m+1) (Nat.succ_pos m)
  have hk := hr.pos
  let u := noise (m+1:ℕ) k
  let D := radius d (m+1:ℕ) k
  have hs : 0 < shift k := by unfold shift; positivity
  have ha : 0 < u := by unfold u noise; positivity
  have hd' : 0 ≤ D := by unfold D radius radiusConst; positivity
  have hc : 2*traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*u^2 := by
    rw [← Nat.cast_succ]
    exact hr.variance
  have hh : 2 * returnMass (m+1) (2*D) (gridWord (Nat.succ_pos m))
      (B : Measure (WalkPath d)) ≤ ((k^13:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (hret k (Nat.succ_pos m) hm (2*D)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans hr.mass
  obtain ⟨h₁,h₂⟩ := gain_budget hB hu hr hm hb
  have hdom := hu.domination hB.unit_centered hfull hs.le hr.density
  have ht := h.gap_comparison hB (measurable_clip _ _) hr.reject hdom hr.cost hm
    (by positivity : 0 < k^13) ha hs hd' hc hr.gap hh (4*k)
  have ht' : a B k ≤ 2*((4*k*k^13:ℕ):ℝ)*gapMean B m (14*u) + 1 := by
    rw [a,← hm]
    exact ht.trans (add_le_add le_rfl h₁)
  obtain ⟨K,hK,hg,hw⟩ := hB.gain_from_gap hk h₂ ht'
  exact ⟨m,K,u,hm,hK,ha,hc,hg,hw,rfl⟩

theorem WalkIID.grid_gain (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    GridGain B (traceVariance X (P : Measure Ω)) := by
  filter_upwards [h.gain_with_noise hB hf hd] with k hk
  obtain ⟨m,K,u,hm,hK,ha,hc,hg,hw,_⟩ := hk
  exact ⟨m,K,u,hm,hK,ha,hc,hg,hw⟩

theorem WalkIID.gap_complete (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    GapComplete B (traceVariance X (P : Measure Ω)) :=
  (h.grid_gain hB hf hd).complete

#print axioms WalkIID.gain_with_noise
#print axioms WalkIID.grid_gain
#print axioms WalkIID.gap_complete
end
end KiwiLean.P5d
