# S0006 exact crossover: source checkpoint (2026-12-23 00:45 UTC)

These are source drafts pending strict verification; do not infer a green badge. Some have older passed predecessor files. The compiled dependencies are checkpointed separately.

## KiwiLean/S0006/CrossoverAssemblyBasics.lean

SHA256: fdc1c2fd433ba4c287416316868a2f6848296fcfba8f77277dcb492845d369b5

````lean
import KiwiLean.S0006.CrossoverTransport
import KiwiLean.S0006.CrossoverActualQ
import KiwiLean.S0006.CrossoverRealBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Consolidated basic comparison endpoints: actual event transport, normalized
inverse chi, regime arithmetic, moving thresholds and varying-space weak limits.
These proofs share one import pass to avoid redundant compiler startup. -/



/-! The exact sampled-section event under uniform volume is the sublevel
event of the normalized, actual inverse-Gram statistic. Only the
full-rank-almost-sure fact is supplied here; the Gaussian law proves it. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Metric Set WithLp Filter
open scoped ENNReal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

def crossoverSectionEvent (α : ℝ) (ι : Type*) : Set (ι → WithLp 2 (ℝ × F)) :=
  {p | Convex ℝ (crossoverAmbientBody F α ∩
    (Submodule.span ℝ (range p) : Set (WithLp 2 (ℝ × F))))}

theorem crossover_event_measure_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ha : 1/2<α) (ha1 : α<1) (hd : 2≤Fintype.card ι)
    (hLI : ∀ᵐ p ∂(Measure.pi (fun _ : ι =>
      uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F)))),
      LinearIndependent ℝ (fun i => radialDirection (p i).2)) :
    (Measure.pi (fun _ : ι => uniformIn (crossoverAmbientBody F α)))
        (crossoverSectionEvent α ι) =
      (Measure.pi (fun _ : ι => uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F))))
        {p | inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
          1/(2*α-1)} := by
  let μ := Measure.pi (fun _ : ι => uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F)))
  let e := MeasurableEquiv.piCongrRight (fun _ : ι => MeasurableEquiv.toLp 2 (ℝ × F))
  have he : μ.map e = Measure.pi (fun _ : ι => uniformIn (crossoverAmbientBody F α)) :=
    crossover_iid_transport (F:=F) α (by linarith) ha1
  rw [←he,e.map_apply]
  apply measure_congr
  filter_upwards [hLI] with p hp
  have hn : ∀ i, (p i).2≠0 := by
    intro i hi
    have H := hp.ne_zero i
    exact H (by simp [radialDirection,hi])
  change Convex ℝ ({x : WithLp 2 (ℝ × F) | paramGauge α (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) = _
  exact propext (actual_crossover_section_iff_Q p hn hp hd ha ha1)

#print axioms crossover_event_measure_eq
end KiwiLean.S0006



/-! Exact normalization of the inverse-chi comparison and conversion into
a random threshold for the chi-square survival probability. -/
namespace KiwiLean.S0006
open MeasureTheory Set Filter
open scoped ENNReal

theorem normalized_inverseChi_value {n m k d H X : ℝ} (hn : 0<n) (hk : 0<k) (hd : 0<d) :
    (m*(H*X⁻¹))/(k*Real.sqrt n/d) =
      (m/n)*(Real.sqrt n*H/k)/(X/d) := by
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  by_cases hx : X=0
  · simp [hx]
  · field_simp [hn.ne',hk.ne',hd.ne',hs.ne',hx]
    ring_nf
    rw [Real.sq_sqrt hn.le]

theorem inverseChi_threshold_iff {a x s : ℝ} (hx : 0<x) (hs : 0<s) :
    a/x≤s ↔ a/s≤x := by
  rw [div_le_iff₀ hx,div_le_iff₀ hs,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem inverseChi_threshold_measure (μ : Measure Ω) (A X : Ω→ℝ) {s : ℝ} (hs : 0<s)
    (hX : ∀ᵐ w ∂μ, 0<X w) :
    μ {w | A w/X w≤s} = μ {w | A w/s≤X w} := by
  apply measure_congr
  filter_upwards [hX] with w hw
  exact propext (inverseChi_threshold_iff hw hs)

#print axioms normalized_inverseChi_value
#print axioms inverseChi_threshold_measure
end KiwiLean.S0006



/-! Exact limiting normalized thresholds and their equivalence to the
three regimes in the crossover manuscript. -/
namespace KiwiLean.S0006
open Filter
open scoped Topology

theorem proportional_threshold_limit {r k : ℕ→ℝ} {γ κ : ℝ}
    (hr : Tendsto r atTop (𝓝 γ)) (hk : Tendsto k atTop (𝓝 κ))
    (hγ : 0<γ) (hκ : 0<κ) :
    Tendsto (fun n => (1-r n)/(2*k n*r n)) atTop (𝓝 ((1-γ)/(2*κ*γ))) := by
  apply (tendsto_const_nhds.sub hr).div ((hk.const_mul 2).mul hr)
  positivity

theorem near_full_threshold_limit {r : ℕ→ℝ} (hr : Tendsto r atTop (𝓝 1))
    {lam : ℝ} (h : 0<lam) :
    Tendsto (fun n => 1/(2*lam*r n)) atTop (𝓝 (1/(2*lam))) := by
  have H := (tendsto_const_nhds (x:=1)).div (hr.const_mul (2*lam)) (by positivity)
  change Tendsto (fun n => 1/(2*lam*r n)) atTop (𝓝 (1/(2*lam*1))) at H
  simpa only [mul_one] using H

theorem fixed_codim_threshold_limit {r : ℕ→ℝ} (hr : Tendsto r atTop (𝓝 1))
    {lam d : ℝ} (h : 0<lam) :
    Tendsto (fun n => d/(2*lam*r n)) atTop (𝓝 (d/(2*lam))) := by
  have H := (tendsto_const_nhds (x:=d)).div (hr.const_mul (2*lam)) (by positivity)
  change Tendsto (fun n => d/(2*lam*r n)) atTop (𝓝 (d/(2*lam*1))) at H
  simpa only [mul_one] using H

theorem proportional_phase_below {γ κ M : ℝ} (hγ : 0<γ) (hκ : 0<κ) (hM : 0≤M) :
    M<(1-γ)/(2*κ*γ) ↔ γ<1/(1+2*κ*M) := by
  rw [lt_div_iff₀ (by positivity : 0<2*κ*γ),lt_div_iff₀ (by positivity : 0<1+2*κ*M)]
  constructor <;> intro H <;> nlinarith

theorem proportional_phase_above {γ κ M : ℝ} (hγ : 0<γ) (hκ : 0<κ) (hM : 0≤M) :
    (1-γ)/(2*κ*γ)<M ↔ 1/(1+2*κ*M)<γ := by
  rw [div_lt_iff₀ (by positivity : 0<2*κ*γ),div_lt_iff₀ (by positivity : 0<1+2*κ*M)]
  constructor <;> intro H <;> nlinarith

theorem near_full_phase_below {lam M : ℝ} (h : 0<lam) :
    M<1/(2*lam) ↔ 2*lam*M<1 := by rw [lt_div_iff₀ (by positivity : 0<2*lam),mul_comm]
theorem near_full_phase_above {lam M : ℝ} (h : 0<lam) :
    1/(2*lam)<M ↔ 1<2*lam*M := by rw [div_lt_iff₀ (by positivity : 0<2*lam),mul_comm]

theorem fixed_codim_chi_threshold {lam M d X : ℝ} (_hlam : 0<lam) (hd : 0<d) :
    M/(d/(2*lam))≤X/d ↔ 2*lam*M≤X := by
  rw [div_div_eq_mul_div,div_le_div_iff_of_pos_right hd,mul_comm]

#print axioms proportional_threshold_limit
#print axioms fixed_codim_chi_threshold
end KiwiLean.S0006



/-! A moving deterministic threshold and an L¹ coupling error can be passed
to a limiting CDF using only convergence near the target continuity point. -/
namespace KiwiLean.S0006
open Filter
open scoped Topology

theorem cdf_limit_moving_threshold
    (p e tN : ℕ→ℝ) (g : ℕ→ℝ→ℝ) (F : ℝ→ℝ) (t : ℝ)
    (ht : Tendsto tN atTop (𝓝 t)) (he : Tendsto e atTop (𝓝 0))
    (hF : ContinuousAt F t)
    (hg : ∃ ρ>0, ∀ s, dist s t<ρ → Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hmono : ∀ n, Monotone (g n))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (tN n-δ) ≤ p n + e n/δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (tN n+δ) + e n/δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  let e' : ℕ→ℝ := fun n => 2*e n
  have he' : Tendsto e' atTop (𝓝 0) := by simpa [e'] using he.const_mul (2:ℝ)
  apply cdf_limit_local_sandwich p e' g F t hF he' hg
  · intro δ hδ
    have H := Metric.tendsto_nhds.mp ht (δ/2) (by linarith)
    filter_upwards [H,hlo (δ/2) (by linarith)] with n htn hl
    have htn' := abs_lt.mp (by simpa [Real.dist_eq] using htn : |tN n-t|<δ/2)
    have hmono' := hmono n (show t-δ≤tN n-δ/2 by linarith)
    have heq : e n/(δ/2)=e' n/δ := by dsimp [e']; field_simp [hδ.ne']
    rw [←heq]
    exact hmono'.trans hl
  · intro δ hδ
    have H := Metric.tendsto_nhds.mp ht (δ/2) (by linarith)
    filter_upwards [H,hhi (δ/2) (by linarith)] with n htn hu
    have htn' := abs_lt.mp (by simpa [Real.dist_eq] using htn : |tN n-t|<δ/2)
    have hmono' := hmono n (show tN n+δ/2≤t+δ by linarith)
    have heq : e n/(δ/2)=e' n/δ := by dsimp [e']; field_simp [hδ.ne']
    rw [←heq]
    exact hu.trans (add_le_add_right hmono' _)

#print axioms cdf_limit_moving_threshold
end KiwiLean.S0006



/-! Limit of an inverse-positive-random-variable comparison without any
common sample space or independence requirement for the final squeeze. -/
namespace KiwiLean.S0006
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem inverseChi_cdf_limit {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (A X : ∀ n, Ω n→ℝ) (a s : ℝ) (hs : 0<s)
    (hX : ∀ᶠ n in atTop, ∀ᵐ w ∂(μ n), 0<X n w)
    (hA : ∀ δ>0, Tendsto (fun n => (μ n).real {w | δ≤|A n w-a|}) atTop (𝓝 0))
    (F : ℝ→ℝ) (hF : ContinuousAt F (a/s))
    (hg : ∃ ρ>0, ∀ t, dist t (a/s)<ρ →
      Tendsto (fun n => (μ n).real {w | t≤X n w}) atTop (𝓝 (F t))) :
    Tendsto (fun n => (μ n).real {w | A n w/X n w≤s}) atTop (𝓝 (F (a/s))) := by
  let p n := (μ n).real {w | A n w/X n w≤s}
  let g n t := (μ n).real {w | t≤X n w}
  let e n δ := (μ n).real {w | δ≤|A n w/s-a/s|}
  have he (δ : ℝ) (hδ : 0<δ) : Tendsto (fun n => e n δ) atTop (𝓝 0) := by
    have hset (n : ℕ) :
        {w : Ω n | δ≤|A n w/s-a/s|} = {w | δ*s≤|A n w-a|} := by
      ext w
      rw [mem_setOf_eq,mem_setOf_eq,←sub_div,abs_div,abs_of_pos hs,le_div_iff₀ hs]
    simpa only [e,hset] using hA (δ*s) (mul_pos hδ hs)
  have hlo (δ : ℝ) (_hδ : 0<δ) :
      ∀ᶠ n in atTop, g n (a/s+δ)≤p n+e n δ := by
    filter_upwards [hX] with n hx
    have h := random_threshold_lower_real (μ n) (fun w => A n w/s) (X n) (a/s) δ
    have hq := inverseChi_threshold_measure (μ n) (A n) (X n) hs hx
    change (μ n).real {w | a/s+δ≤X n w}≤
      (μ n).real {w | A n w/X n w≤s} + (μ n).real {w | δ≤|A n w/s-a/s|}
    simpa only [measureReal_def,hq] using h
  have hhi (δ : ℝ) (_hδ : 0<δ) :
      ∀ᶠ n in atTop, p n≤g n (a/s-δ)+e n δ := by
    filter_upwards [hX] with n hx
    have h := random_threshold_upper_real (μ n) (fun w => A n w/s) (X n) (a/s) δ
    have hq := inverseChi_threshold_measure (μ n) (A n) (X n) hs hx
    change (μ n).real {w | A n w/X n w≤s}≤
      (μ n).real {w | a/s-δ≤X n w} + (μ n).real {w | δ≤|A n w/s-a/s|}
    simpa only [measureReal_def,hq] using h
  exact survival_limit_randomThreshold p e g F (a/s) hF he hg hlo hhi

/-- Multiplication by a deterministic sequence approaching one preserves
probability convergence even when probability spaces vary with n. -/
theorem scale_probability_limit {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (A : ∀ n, Ω n→ℝ) (a : ℝ) (c : ℕ→ℝ)
    (hc : Tendsto c atTop (𝓝 1))
    (hA : ∀ δ>0, Tendsto (fun n => (μ n).real {w | δ≤|A n w-a|}) atTop (𝓝 0)) :
    ∀ ε>0, Tendsto (fun n => (μ n).real {w | ε≤|c n*A n w-a|}) atTop (𝓝 0) := by
  intro ε hε
  have hc' := Metric.tendsto_nhds.mp hc 1 zero_lt_one
  have hcp : 0<ε/(2*(|a|+1)) := by positivity
  have hcd := Metric.tendsto_nhds.mp hc (ε/(2*(|a|+1))) hcp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hA (ε/4) (by linarith)) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hc',hcd] with n hn1 hn2
  have hn1' : |c n-1|<1 := by simpa [Real.dist_eq] using hn1
  have hn2' : |c n-1|<ε/(2*(|a|+1)) := by simpa [Real.dist_eq] using hn2
  have hcn : |c n|≤2 := by
    have hh := abs_add_le (c n-1) (1:ℝ)
    rw [sub_add_cancel,abs_one] at hh
    linarith
  have hsmall : |c n-1|*|a|<ε/2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0<2*(|a|+1))).mp hn2'
    nlinarith [abs_nonneg (c n-1)]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  change ε≤|c n*A n w-a| at hw
  change ε/4≤|A n w-a|
  have heq : c n*A n w-a=c n*(A n w-a)+(c n-1)*a := by ring
  have hsum : |c n*A n w-a|≤ |c n|*|A n w-a|+|c n-1|*|a| := by
    rw [heq]; simpa only [abs_mul] using abs_add_le (c n*(A n w-a)) ((c n-1)*a)
  have hprod := mul_le_mul_of_nonneg_right hcn (abs_nonneg (A n w-a))
  linarith

#print axioms inverseChi_cdf_limit
#print axioms scale_probability_limit
end KiwiLean.S0006

````

## KiwiLean/S0006/Dec23SlopeCoordinates.lean

SHA256: 351e4d188508ed38053eb5daf6f7b8296ac9d43c6e2d1ad6d78c00eaee97c356

````lean
import KiwiLean.S0006.Dec23EmpiricalChebyshev
import KiwiLean.S0006.Dec23SlopeInputs
import KiwiLean.S0006.Dec23QuarticMoments
import Mathlib.MeasureTheory.Integral.Gamma
import KiwiLean.S0006.PhysicalPolar

/-! The empirical squared latitude under the actual iid, uniform-in-volume
samples converges in probability for every divergent sample count. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
noncomputable section

def avgSq (n l : ℕ) (w : Fin l → XSpace n) : ℝ :=
  (∑ i, (scaledSlope n (w i))^2)/l

/-- The measured average in `empirical_slope_law` is exactly the squared
slope-vector norm divided by k/sqrt(n), with no asymptotic replacement. -/
lemma avgSq_eq_slopeEnergy (n l : ℕ) (w : Fin l → XSpace n) :
    avgSq n l w = (∑ i, ((w i).1/‖(w i).2‖)^2)/((l:ℝ)/sqrt n) := by
  have hv (p : XSpace n) : (scaledSlope n p)^2 = sqrt n*(p.1/‖p.2‖)^2 := by
    rw [scaledSlope,mul_div_assoc,mul_pow,scale_sq]
  unfold avgSq
  simp_rw [hv]
  rw [←Finset.mul_sum,div_div_eq_mul_div,mul_comm]

/-- Genuine finite-sample concentration in the original Lebesgue body,
including the observed fourth moment in the numerator. -/
theorem finite_empirical_chebyshev {n l : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1)
    (hl : 0<l) {eps : ℝ} (heps : 0<eps) :
    (Measure.pi (fun _ : Fin l => onePoint n k))
      {w | eps ≤ |avgSq n l w - slopeMoment n 1 k|} ≤
      ENNReal.ofReal (slopeMoment n 2 k/((l:ℝ)*eps^2)) := by
  let μ := onePoint n k
  let : IsProbabilityMeasure μ := onePoint_probability hn hk
  let X : XSpace n → ℝ := fun p => (scaledSlope n p)^2
  have hXmeas : AEStronglyMeasurable X μ := by
    apply Measurable.aestronglyMeasurable
    unfold X scaledSlope; fun_prop
  have hX2 : MemLp X 2 μ := by
    apply (memLp_two_iff_integrable_sq hXmeas).2
    change Integrable (fun p : XSpace n => ((scaledSlope n p)^2)^2) (onePoint n k)
    simp_rw [←pow_mul]
    exact scaled_power_integrable (j:=2) hn (by decide) hk
  have HC := iid_mean_chebyshev μ hX2 hl heps
  have hi : (∫ p, X p ∂μ)=slopeMoment n 1 k := rfl
  have hi2 : (∫ p, (X p)^2 ∂μ)=slopeMoment n 2 k := by
    change (∫ p : XSpace n, ((scaledSlope n p)^2)^2 ∂onePoint n k) =
      ∫ p : XSpace n, (scaledSlope n p)^(2*2) ∂onePoint n k
    simp_rw [←pow_mul]
  rw [hi,hi2] at HC
  exact HC

theorem empirical_slope_law {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => onePoint n (ks n)))
        {w | eps ≤ |avgSq n (l n) w - (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|})
      atTop (𝓝 0) := by
  let L (j : ℕ) := (∫ u, limitKernel j a u)/(∫ u, limitKernel 0 a u)
  have h1 := slope_moment_limit (j:=1) hk hbound (by decide)
  have h2 := slope_moment_limit (j:=2) hk hbound (by decide)
  have haeps : ∀ᶠ n in atTop, |slopeMoment n 1 (ks n)-L 1|<eps/2 :=
    (Metric.tendsto_nhds.1 h1 (eps/2) (half_pos heps)).mono (by intro n hn; exact hn)
  have hlreal : Tendsto (fun n => (l n:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hl
  have hrinv : Tendsto (fun n => ((l n:ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hlreal
  have hsmall : Tendsto (fun n => slopeMoment n 2 (ks n)/((l n:ℝ)*(eps/2)^2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
      using (h2.mul hrinv).div_const ((eps/2)^2)
  have hU := ENNReal.tendsto_ofReal hsmall
  rw [ENNReal.ofReal_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound,haeps,hl.eventually (eventually_gt_atTop (0:ℕ))]
    with n hn hb hMean hln
  have HC := finite_empirical_chebyshev hn hb hln (half_pos heps)
  refine (measure_mono (fun w hw => ?_)).trans HC
  change eps ≤ |avgSq n (l n) w - L 1| at hw
  change eps/2 ≤ |avgSq n (l n) w-slopeMoment n 1 (ks n)|
  linarith [abs_sub_le (avgSq n (l n) w) (slopeMoment n 1 (ks n)) (L 1)]

#print axioms empirical_slope_law
#print axioms finite_empirical_chebyshev
end
end KiwiLean.S0006.Quartic

/-! The exact zero-parameter crossover constant. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

lemma quartic_zero_integral (j : ℕ) :
    (∫ u, limitKernel j 0 u) =
      2 * ((1/8:ℝ)^(-(2*j+1:ℝ)/4) * (1/4) * Gamma ((2*j+1:ℝ)/4)) := by
  let f := limitKernel j 0
  have heven (u : ℝ) : f (-u)=f u := by
    change (-u)^(2*j)*exp (0*(-u)^2-(-u)^4/8) = u^(2*j)*exp (0*u^2-u^4/8)
    rw [pow_mul (-u) 2 j,pow_mul u 2 j,show (-u)^2=u^2 by ring,show (-u)^4=u^4 by ring]
  have hneg : (∫ u in Iic 0, f u) = ∫ u in Ioi 0, f u := by
    simpa only [neg_zero,heven] using (integral_comp_neg_Ioi 0 f).symm
  have H := integral_rpow_mul_exp_neg_mul_rpow (p:=4) (q:=((2*j:ℕ):ℝ)) (b:=1/8)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*j)]) (by norm_num)
  have HI : (∫ u in Ioi 0, f u) =
      (1/8:ℝ)^(-(2*j+1:ℝ)/4) * (1/4) * Gamma ((2*j+1:ℝ)/4) := by
    convert H using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp [f,limitKernel]
      rw [Real.rpow_natCast,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      congr 2; ring
    · push_cast; rfl
  change (∫ u, f u) = _
  rw [←integral_add_compl (s:=Ioi 0) measurableSet_Ioi (limit_integrable j (show (0:ℝ)≤1 by norm_num)),compl_Ioi,hneg,HI]
  ring

theorem quartic_second_zero :
    (∫ u, limitKernel 1 0 u)/(∫ u, limitKernel 0 0 u) = sqrt 8 * Gamma (3/4) / Gamma (1/4) := by
  rw [quartic_zero_integral,quartic_zero_integral]
  norm_num only [Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,zero_add]
  norm_num only [show (2+1:ℝ)=3 by norm_num]
  have hp : (0:ℝ)<1/8 := by norm_num
  have hr : (1/8:ℝ)^(-(3/4:ℝ)) = sqrt 8 * (1/8:ℝ)^(-(1/4:ℝ)) := by
    rw [show -(3/4:ℝ)=-(1/2:ℝ) + -(1/4:ℝ) by ring,Real.rpow_add hp]
    congr 1
    rw [Real.rpow_neg hp.le,←Real.inv_rpow hp.le,show (1/8:ℝ)⁻¹ = 8 by norm_num,sqrt_eq_rpow]
  have hb := Real.rpow_pos_of_pos hp (-(1/4:ℝ))
  have cancel (x b A B : ℝ) (hb' : b≠0) :
      2*(x*b*(1/4)*A)/(2*(b*(1/4)*B)) = x*A/B := by
    rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ)≠0)]
    rw [show x*b*(1/4)*A = (b*(1/4))*(x*A) by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero hb' (by norm_num : (1/4:ℝ)≠0))
  simp only [neg_div]
  rw [hr]
  exact cancel _ _ _ _ hb.ne'

#print axioms quartic_second_zero
end
end KiwiLean.S0006.Quartic

namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal Topology
noncomputable section

/-- The same physical marginal used by the transverse angular disintegration. -/
theorem oneSlope_actual (n : ℕ) (k : ℝ) :
    oneSlope n k = physicalSlopeLaw (Fin (n-1)) (alphaN n k) := rfl

/-- Raw energy under the exact iid slope product measure, rather than a
hypothetical scalar array with the same moments. -/
theorem empirical_slope_coordinates {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => oneSlope n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|}) atTop (𝓝 0) := by
  refine (empirical_slope_law hk hbound hl heps).congr' ?_
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound] with n hn hb
  let : IsProbabilityMeasure (oneSlope n (ks n)) := oneSlope_probability hn hb
  let e (h : Fin (l n) → ℝ) := (∑ i, h i^2)/((l n:ℝ)/sqrt n)
  let m := (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hA : MeasurableSet {h : Fin (l n)→ℝ | eps ≤ |e h - m|} :=
    measurableSet_le measurable_const ((he.sub_const m).abs)
  have H := measurePreserving_pi (fun _ : Fin (l n) => onePoint n (ks n))
    (fun _ => oneSlope n (ks n)) (fun _ => slope_pushforward n (ks n))
  have Hset := H.measure_preimage hA.nullMeasurableSet
  simpa only [preimage_setOf_eq,slopeCoordinate,←avgSq_eq_slopeEnergy,e,m] using Hset

/-- The same energy convergence, literally in the product marginal used in
the verified angular/Gaussian splitting theorem. -/
theorem empirical_actual_slope_columns {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (physicalSlopeColumns (Fin (n-1)) (Fin (l n)) (alphaN n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               (∫ u, limitKernel 1 a u)/(∫ u, limitKernel 0 a u)|}) atTop (𝓝 0) :=
  empirical_slope_coordinates hk hbound hl heps

#print axioms empirical_actual_slope_columns
/-- The two near-full-dimensional regimes use the explicit zero-parameter
constant, without an abstract moment constant left as an input. -/
theorem empirical_slope_coordinates_zero {ks : ℕ→ℝ} (hk : Tendsto ks atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n => (Measure.pi (fun _ : Fin (l n) => oneSlope n (ks n)))
        {h | eps ≤ |(∑ i, h i ^ 2)/((l n:ℝ)/sqrt n) -
               sqrt 8 * Gamma (3/4) / Gamma (1/4)|}) atTop (𝓝 0) := by
  rw [←quartic_second_zero]
  exact empirical_slope_coordinates hk hbound hl heps

#print axioms empirical_slope_coordinates_zero
#print axioms physical_variance_limit
#print axioms empirical_slope_coordinates
#print axioms quartic_second_zero
end
end KiwiLean.S0006.Quartic

````

## KiwiLean/S0006/GramErrorScale.lean

SHA256: e3a0f9c46bc10b9275f84a54385dc95e2d81c6de80067a8b0927b4548bf63aa2

````lean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dimension-uniform simplification of the physical-versus-Gaussian
L¹ bound after dividing by k√n/d. Valid including fixed codimension 3. -/
namespace KiwiLean.S0006
open Filter Real
open scoped Topology

noncomputable def gramRelErr (m : ℝ) : ℝ := 2*sqrt (2/(m-2))+2/(m-2)

theorem normalized_gram_error_bound {n m k d V C err : ℝ}
    (hn : 0<n) (hm : 2<m) (hmn : m≤n) (hk : 0<k) (hd : 3≤d)
    (hV0 : 0≤V) (hV : sqrt n*V≤C)
    (he : err ≤ gramRelErr m * (V*(k*((m-2)/(d-2))))) :
    err/(k*sqrt n/d) ≤ 3*C*gramRelErr m := by
  have hs : 0<sqrt n := sqrt_pos.mpr hn
  have hC0 : 0≤C := (mul_nonneg hs.le hV0).trans hV
  have hd0 : 0<d := by linarith
  have hd2 : 0<d-2 := by linarith
  have hm2 : 0<m-2 := by linarith
  have he0 : 0≤gramRelErr m := by unfold gramRelErr; positivity
  have hr1 : (m-2)/n ≤ 1 := (div_le_one hn).2 (by linarith)
  have hr2 : d/(d-2)≤3 := (div_le_iff₀ hd2).2 (by linarith)
  have heq : gramRelErr m * (V*(k*((m-2)/(d-2)))) / (k*sqrt n/d) =
    gramRelErr m * ((sqrt n * V) * ((m-2)/n) * (d/(d-2))) := by
    field_simp [hs.ne',hk.ne',hd0.ne',hn.ne',hd2.ne']
    ring_nf <;> rw [Real.sq_sqrt hn.le] <;> ring
  calc _ ≤ _ := div_le_div_of_nonneg_right he (by positivity : 0≤k*sqrt n/d)
       _ = _ := heq
       _ ≤ gramRelErr m * (C * 1 * 3) := by
           gcongr
       _ = _ := by ring

theorem gramRelErr_tendsto_zero {m : ℕ→ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => gramRelErr (m n)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n => (2:ℝ)/(m n-2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2:ℝ) hm)
  have hs := (continuous_sqrt.tendsto 0).comp hdiv
  simpa [gramRelErr,Function.comp_def] using (hs.const_mul 2).add hdiv

end KiwiLean.S0006
#print axioms KiwiLean.S0006.normalized_gram_error_bound

````

## KiwiLean/S0006/GramJoint.lean

SHA256: 632982beaaa283da29b1a6aac1137139b4cfd9803751cf579130b50afe13d25c

````lean
import KiwiLean.S0006.InverseGram
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

/-! Joint Borel measurability and positivity of the inverse-Gram statistic,
including the totalized singular locus. -/
namespace KiwiLean.S0006
open MeasureTheory Matrix
open scoped Matrix BigOperators
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inverseGramQ_nonneg_all (w : ι → F) (h : ι → ℝ) : 0 ≤ inverseGramQ w h := by
  by_cases hw : LinearIndependent ℝ w
  · exact inverseGramQ_nonneg w hw h
  · have hs : ¬ IsUnit (Matrix.gram ℝ w).det := by
      simpa only [isUnit_iff_ne_zero,Matrix.det_gram_ne_zero_iff_linearIndependent] using hw
    simp [inverseGramQ,Matrix.nonsing_inv_apply_not_isUnit _ hs]

theorem measurable_inverseGramQ_joint [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] :
    Measurable (fun p : (ι→F) × (ι→ℝ) => inverseGramQ p.1 p.2) := by
  let G := fun w : ι→F => Matrix.gram ℝ w
  have hc : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).inner (continuous_apply j)
  have hi : Measurable (fun w => (G w)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact hc.matrix_det.measurable.inv.smul hc.matrix_adjugate.measurable
  change Measurable (fun p : (ι→F)×(ι→ℝ) => ∑ i, p.2 i * ∑ j, (G p.1)⁻¹ i j*p.2 j)
  apply Finset.measurable_fun_sum
  intro i _
  apply ((measurable_pi_apply i).comp measurable_snd).mul
  apply Finset.measurable_fun_sum
  intro j _
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hi.comp measurable_fst))).mul
    ((measurable_pi_apply j).comp measurable_snd))

end KiwiLean.S0006
#print axioms KiwiLean.S0006.measurable_inverseGramQ_joint

````

## KiwiLean/S0006/GramCoupling.lean

SHA256: e8da4146e86a3cb776edeb5d7eccb6df2a517c046b4f611b2a2007d8849f678d

````lean
import KiwiLean.S0006.GaussianGramLaw
import KiwiLean.S0006.AngularFullRank
import KiwiLean.S0006.GramJoint

/-! A single finite coupling of directions, physical iid slopes, and
independent chi radii. Its Gaussian comparison has the exact integrated
inverse-chi distribution, with no conditioned-on-data assumptions. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

abbrev GramSample (I J : Type*) [Fintype I] :=
  (J → EuclideanSpace ℝ I) × (J → ℝ × ℝ)

noncomputable def gramCoupling (I J : Type*) [Fintype I] [Fintype J] (μ : Measure ℝ) :
    Measure (GramSample I J) :=
  (gaussDirectionColumns I J).prod (Measure.pi (fun _ : J => μ.prod (chiSquaredLaw (Fintype.card I))))

instance gramCoupling_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gramCoupling I J μ) := by
  unfold gramCoupling; infer_instance

noncomputable def slopeCoordinates (p : GramSample I J) : J→ℝ := fun i=>(p.2 i).1
noncomputable def chiCoordinates (p : GramSample I J) : J→ℝ := fun i=>(p.2 i).2
noncomputable def coupledGauss (p : GramSample I J) : J→EuclideanSpace ℝ I :=
  rebuildGauss (p.1,chiCoordinates p)

theorem gramCoupling_split (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (p.1,(slopeCoordinates p,chiCoordinates p)))
      (gramCoupling I J μ) ((gaussDirectionColumns I J).prod
        ((Measure.pi (fun _ : J=>μ)).prod (chiRadiusSqColumns I J))) :=
  (MeasurePreserving.id _).prod (measurePreserving_arrowProdEquivProdArrow ℝ ℝ J
    (fun _ => μ) (fun _ => chiSquaredLaw (Fintype.card I)))

theorem gramCoupling_direction_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (p.1,slopeCoordinates p))
      (gramCoupling I J μ) ((gaussDirectionColumns I J).prod (Measure.pi (fun _ : J=>μ))) :=
  ((MeasurePreserving.id _).prod (measurePreserving_fst (ν:=chiRadiusSqColumns I J))).comp
    (gramCoupling_split μ)

theorem gramCoupling_gaussian_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : GramSample I J => (slopeCoordinates p,coupledGauss p))
      (gramCoupling I J μ) ((Measure.pi (fun _ : J=>μ)).prod (gaussianColumns I J)) := by
  let W := gaussDirectionColumns I J
  let V := chiRadiusSqColumns I J
  let H := Measure.pi (fun _ : J=>μ)
  have h1 := ((MeasurePreserving.id W).prod (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (H.prod V) (V.prod H))).comp (gramCoupling_split (I:=I) (J:=J) μ)
  have h2 := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc W V H)).comp h1
  have hG : MeasurePreserving (rebuildGauss (I:=I) (J:=J)) (W.prod V) (gaussianColumns I J) :=
    ⟨rebuildGauss_measurable,gaussianColumns_reconstruction⟩
  have h3 := (hG.prod (MeasurePreserving.id H)).comp h2
  exact Measure.measurePreserving_swap.comp h3

theorem map_prod_slices_eq {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (ρ : Measure A) (μ : Measure B) [SFinite μ]
    (ν : Measure C) [SFinite ν] (f : A×B→D) (g : A×C→D)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a, μ.map (fun b=>f (a,b))=ν.map (fun c=>g (a,c))) :
    (ρ.prod μ).map f=(ρ.prod ν).map g := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,Measure.prod_apply (hf hs),Measure.prod_apply (hg hs)]
  apply lintegral_congr
  intro a
  rw [show Prod.mk a ⁻¹' f ⁻¹' s = (fun b => f (a,b)) ⁻¹' s by ext b; rfl,
    show Prod.mk a ⁻¹' g ⁻¹' s = (fun c => g (a,c)) ⁻¹' s by ext c; rfl]
  have e := congrArg (fun M : Measure D => M s) (he a)
  simpa only [Measure.map_apply (hf.comp (measurable_const.prodMk measurable_id)) hs,
    Measure.map_apply (hg.comp (measurable_const.prodMk measurable_id)) hs] using e

theorem gramCoupling_inverseChi_law {k : ℕ} (hk : k<Fintype.card I) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gramCoupling I (Fin (k+1)) μ).map (fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)) =
      ((Measure.pi (fun _ : Fin (k+1) => μ)).prod (chiSquaredLaw (Fintype.card I-k:ℕ))).map
        (fun p => ‖toLp 2 p.1‖^2 * p.2⁻¹) := by
  let J := Fin (k+1)
  let d := Fintype.card I-k
  let : IsProbabilityMeasure (chiSquaredLaw d) := isProbabilityMeasure_gammaMeasure
    (by change 0<(d:ℝ)/2; exact div_pos (Nat.cast_pos.mpr (by dsimp [d]; omega)) (by norm_num)) (by norm_num)
  let G := gaussianColumns I J
  let H := Measure.pi (fun _ : J => μ)
  let f := fun p : (J→ℝ)×(J→EuclideanSpace ℝ I) => inverseGramQ p.2 p.1
  have mf : Measurable f := measurable_inverseGramQ_joint.comp measurable_swap
  have mp := gramCoupling_gaussian_slope (I:=I) (J:=J) μ
  change (gramCoupling I J μ).map (f ∘ fun p => (slopeCoordinates p,coupledGauss p)) = _
  rw [← Measure.map_map mf mp.measurable,mp.map_eq]
  apply map_prod_slices_eq H G (chiSquaredLaw d) f _ mf (by fun_prop)
  intro h
  exact gaussian_inverseGramQ_law hk (toLp 2 h)

/-- The same law indexed by the actual sample size (not its predecessor). -/
theorem gramCoupling_inverseChi_law_nat (l : ℕ) (hl : 0<l) (hlm : l≤Fintype.card I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gramCoupling I (Fin l) μ).map (fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)) =
      ((Measure.pi (fun _ : Fin l => μ)).prod (chiSquaredLaw (Fintype.card I+1-l:ℕ))).map
        (fun p => ‖toLp 2 p.1‖^2 * p.2⁻¹) := by
  cases l with
  | zero => omega
  | succ k =>
    rw [show Fintype.card I+1-(k+1)=Fintype.card I-k by omega]
    exact gramCoupling_inverseChi_law (by omega) μ

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gramCoupling_inverseChi_law

````

## KiwiLean/S0006/ChiIntegrability.lean

SHA256: 6acc159abf3f9bee5242cfb83e3c949761c181e5f4340d1bbe9ccb623e12e242

````lean
import KiwiLean.S0006.GaussianSchur
import Mathlib.MeasureTheory.Function.L2Space

/-! Integrability and exact second moments for the corrected reciprocal
radii. Chi-square is supported on positive reals. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

theorem chiSquared_integrable_inv {m : ℝ} (hm : 2<m) :
    Integrable (fun x : ℝ => x⁻¹) (chiSquaredLaw m) :=
  Integrable.of_integral_ne_zero ((chiSquared_inverse_moment hm).trans_ne (inv_ne_zero (by linarith)))

noncomputable def chiRadiusFactor (m x : ℝ) := Real.sqrt m / Real.sqrt x

lemma measurable_chiRadiusFactor (m : ℝ) : Measurable (chiRadiusFactor m) := by
  unfold chiRadiusFactor; fun_prop

theorem chiRadiusFactor_sq_eq {m : ℝ} (hm : 0≤m) :
    (fun x => (chiRadiusFactor m x)^2) =ᵐ[chiSquaredLaw m] (fun x => m*x⁻¹) := by
  filter_upwards [chiSquared_ae_positive m] with x hx
  change (Real.sqrt m / Real.sqrt x)^2 = m*x⁻¹
  rw [div_pow,Real.sq_sqrt hm,Real.sq_sqrt hx.le,div_eq_mul_inv]

theorem chiRadiusFactor_integrable_sq {m : ℝ} (hm : 2<m) :
    Integrable (fun x => (chiRadiusFactor m x)^2) (chiSquaredLaw m) :=
  ((chiSquared_integrable_inv hm).const_mul m).congr (chiRadiusFactor_sq_eq (by linarith : 0≤m)).symm

theorem chiRadiusFactor_second {m : ℝ} (hm : 2<m) :
    (∫ x, (chiRadiusFactor m x)^2 ∂chiSquaredLaw m) = m/(m-2) := by
  rw [integral_congr_ae (chiRadiusFactor_sq_eq (by linarith : 0≤m)),integral_const_mul,
    chiSquared_inverse_moment hm,div_eq_mul_inv]

theorem chiRadiusFactor_error_integrable_sq {m : ℝ} (hm : 2<m) :
    Integrable (fun x => (chiRadiusFactor m x-1)^2) (chiSquaredLaw m) := by
  let : IsProbabilityMeasure (chiSquaredLaw m) :=
    isProbabilityMeasure_gammaMeasure (by linarith : 0<m/2) (by norm_num)
  have HI := (chiRadiusFactor_integrable_sq hm).const_mul (2:ℝ)
  apply (HI.add (integrable_const 2)).mono' ((measurable_chiRadiusFactor m).sub measurable_const |>.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (chiRadiusFactor m x-1)^2≤2*(chiRadiusFactor m x)^2+2
  nlinarith [sq_nonneg (chiRadiusFactor m x+1)]

theorem integrable_of_measurable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω→ℝ} (hf : Measurable f) (h2 : Integrable (fun x=>f x^2) μ) :
    Integrable f μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h2).integrable (by norm_num)

end KiwiLean.S0006
#print axioms KiwiLean.S0006.chiRadiusFactor_second

````

## KiwiLean/S0006/QuadraticIntegrability.lean

SHA256: 9ed3058474902a2e50521015f8a8741148e78ec8875df6200cd904a5ead4457d

````lean
import KiwiLean.S0006.GramJoint
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional trace and integrability of inverse-Gram quadratic forms under
centered independent coordinate observations; integrated Young comparison for
a perturbation of these observations. The same file states the closed
product-mean identity, avoiding three expensive cold elaborations. -/

namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix
variable {ι Ω F : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Product integrability, also off the diagonal, before any centering assumption. -/
theorem iid_coord_prod_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (i j : ι) :
    Integrable (fun v : ι → Ω => f (v i)*f (v j)) (Measure.pi (fun _ => μ)) := by
  by_cases h : i=j
  · subst j
    simpa only [sq] using (integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf2)
  · have iid := iIndepFun_pi (X := fun _ : ι => f) (μ := fun _ => μ) (fun _ => hf.aemeasurable)
    exact (iid.indepFun h).integrable_mul (integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf)
      (integrable_comp_eval (μ := fun _ : ι => μ) (i := j) hf)

theorem iid_quadratic_trace (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (h0 : (∫ x, f x ∂μ)=0)
    (A : Matrix ι ι ℝ) :
    (∫ v : ι → Ω, (fun i => f (v i)) ⬝ᵥ (A *ᵥ (fun i => f (v i))) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x^2 ∂μ) * ∑ i, A i i := by
  classical
  let P := Measure.pi (fun _ : ι => μ)
  let X (i : ι) (v : ι → Ω) := f (v i)
  have iid : iIndepFun X P := iIndepFun_pi (X := fun _ : ι => f) (μ := fun _ => μ) (fun _ => hf.aemeasurable)
  have intX (i : ι) : Integrable (X i) P := integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hf
  have intXX (i j : ι) : Integrable (fun v => X i v * X j v) P :=
    iid_coord_prod_integrable μ f hf hf2 i j
  have EXX (i j : ι) : (∫ v, X i v*X j v ∂P) = if i=j then ∫ x, f x^2 ∂μ else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      change (∫ v : ι→Ω, f (v i) * f (v i) ∂P) = _
      simpa only [sq] using (integral_comp_eval (μ:=fun _ : ι => μ) (i:=i) hf2.aestronglyMeasurable)
    · rw [if_neg h]
      have hIX := (iid.indepFun h).integral_fun_mul_eq_mul_integral (intX i).aestronglyMeasurable (intX j).aestronglyMeasurable
      have EX (a : ι) : (∫ v, X a v ∂P) = 0 := (integral_comp_eval (μ := fun _ : ι => μ) (i:=a) hf.aestronglyMeasurable).trans h0
      simpa only [EX, mul_zero] using hIX
  have HH (v : ι → Ω) :
      (fun i => f (v i)) ⬝ᵥ (A *ᵥ (fun i => f (v i))) = ∑ i, ∑ j, A i j*(X i v*X j v) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,X]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have row (i : ι) : (∫ v, ∑ j, A i j*(X i v*X j v) ∂P) = A i i*(∫ x, f x^2 ∂μ) := by
    rw [integral_finsetSum _ (fun j _ => (intXX i j).const_mul (A i j))]
    simp_rw [integral_const_mul,EXX]
    simp [mul_ite]
  simp_rw [HH]
  change (∫ v, ∑ i, ∑ j, A i j*(X i v*X j v) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (intXX i j).const_mul (A i j)))]
  simp_rw [row]
  rw [← Finset.sum_mul, mul_comm]

variable [DecidableEq ι]

theorem iid_inverseGramQ_mean (w : ι → F) (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (h0 : (∫ x, f x ∂μ)=0) :
    (∫ v : ι → Ω, inverseGramQ w (fun i => f (v i)) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x^2 ∂μ) * ∑ i, (Matrix.gram ℝ w)⁻¹ i i :=
  iid_quadratic_trace μ f hf hf2 h0 _

end KiwiLean.S0006
#print axioms KiwiLean.S0006.iid_inverseGramQ_mean

namespace KiwiLean.S0006
open MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix
variable {ι Ω F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inverseGramQ_young (w : ι → F) (hw : LinearIndependent ℝ w) (h δ : ι → ℝ)
    {a : ℝ} (ha : 0 < a) :
    |inverseGramQ w (h+δ) - inverseGramQ w h| ≤
      a*inverseGramQ w h + (1+a⁻¹)*inverseGramQ w δ := by
  let Z (v : ι → ℝ) : F := ∑ i, (((Matrix.gram ℝ w)⁻¹ *ᵥ v) i) • w i
  have rep (v : ι → ℝ) : inverseGramQ w v = ‖Z v‖^2 := (inverseGramQ_norm w hw v).symm
  have hadd : Z (h+δ) = Z h + Z δ := by
    simp [Z,Matrix.mulVec_add,add_smul,Finset.sum_add_distrib]
  rw [rep,rep,rep,hadd,norm_add_sq_real]
  have hi := abs_le.mp (abs_real_inner_le_norm (Z h) (Z δ))
  have young : 2*‖Z h‖*‖Z δ‖ ≤ a*‖Z h‖^2+a⁻¹*‖Z δ‖^2 := by
    apply (le_of_mul_le_mul_left _ ha : _ ≤ _)
    have hsq := sq_nonneg (a*‖Z h‖-‖Z δ‖)
    calc a * (2 * ‖Z h‖ * ‖Z δ‖) ≤ a^2 * ‖Z h‖^2 + ‖Z δ‖^2 := by nlinarith
         _ = a * (a * ‖Z h‖^2 + a⁻¹ * ‖Z δ‖^2) := by field_simp [ha.ne']; ring
  apply abs_le.mpr
  constructor <;> nlinarith only [young,hi.1,hi.2,sq_nonneg ‖Z δ‖]

theorem mean_inverseGramQ_young [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ι → F) (h δ : Ω → ι → ℝ) (hw : ∀ᵐ ω ∂μ, LinearIndependent ℝ (w ω))
    (hQ : Integrable (fun ω => inverseGramQ (w ω) (h ω)) μ)
    (hN : Integrable (fun ω => inverseGramQ (w ω) (δ ω)) μ) {a : ℝ} (ha : 0<a) :
    (∫ ω, |inverseGramQ (w ω) (h ω + δ ω) - inverseGramQ (w ω) (h ω)| ∂μ) ≤
      a*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) +
        (1+a⁻¹)*(∫ ω, inverseGramQ (w ω) (δ ω) ∂μ) := by
  calc _ ≤ ∫ ω, a*inverseGramQ (w ω) (h ω) + (1+a⁻¹)*inverseGramQ (w ω) (δ ω) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((hQ.const_mul a).add (hN.const_mul _))
          filter_upwards [hw] with ω hω
          exact inverseGramQ_young _ hω _ _ ha
       _ = _ := by
          rw [integral_add (f := fun ω => a*inverseGramQ (w ω) (h ω))
            (g := fun ω => (1+a⁻¹)*inverseGramQ (w ω) (δ ω))
            (hQ.const_mul _) (hN.const_mul _),integral_const_mul,integral_const_mul]

theorem mean_inverseGramQ_relative [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ι → F) (h δ : Ω → ι → ℝ) (hw : ∀ᵐ ω ∂μ, LinearIndependent ℝ (w ω))
    (hQ : Integrable (fun ω => inverseGramQ (w ω) (h ω)) μ)
    (hN : Integrable (fun ω => inverseGramQ (w ω) (δ ω)) μ) {c : ℝ} (hc : 0<c)
    (hsmall : (∫ ω, inverseGramQ (w ω) (δ ω) ∂μ) ≤ c*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ)) :
    (∫ ω, |inverseGramQ (w ω) (h ω + δ ω) - inverseGramQ (w ω) (h ω)| ∂μ) ≤
      (2*Real.sqrt c+c)*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) := by
  let a := Real.sqrt c
  have ha : 0<a := Real.sqrt_pos.mpr hc
  have ha2 : a^2=c := Real.sq_sqrt hc.le
  calc _ ≤ _ := mean_inverseGramQ_young μ w h δ hw hQ hN ha
       _ ≤ a*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ) +
            (1+a⁻¹)*(c*(∫ ω, inverseGramQ (w ω) (h ω) ∂μ)) := by gcongr
       _ = _ := by
            change _ = (2*a+c)*_
            rw [← ha2]
            field_simp [ha.ne']; ring

end KiwiLean.S0006
#print axioms KiwiLean.S0006.mean_inverseGramQ_young
#print axioms KiwiLean.S0006.mean_inverseGramQ_relative

namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix BigOperators
variable {ι Ω F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem integrable_iid_inverseGramQ [MeasurableSpace Ω] (w : ι → F)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x^2) μ) :
    Integrable (fun x : ι→Ω => inverseGramQ w (fun i => f (x i))) (Measure.pi (fun _=>μ)) := by
  let P := Measure.pi (fun _ : ι=>μ)
  let X (i : ι) (v : ι→Ω) := f (v i)
  have intXX (i j : ι) : Integrable (fun v => X i v*X j v) P :=
    iid_coord_prod_integrable μ f hf hf2 i j
  let A := (Matrix.gram ℝ w)⁻¹
  change Integrable (fun v : ι→Ω => ∑ i, X i v * (∑ j, A i j * X j v)) P
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply ((intXX i j).const_mul (A i j)).congr
  apply Filter.Eventually.of_forall
  intro v
  change A i j*(X i v*X j v)=X i v*(A i j*X j v)
  ring

theorem iid_inverseGramQ_product_mean [MeasurableSpace Ω] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (W : Measure (ι→F)) [SFinite W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hfM : Measurable f) (hf : Integrable f μ) (hf2 : Integrable (fun x=>f x^2) μ)
    (h0 : (∫ x, f x ∂μ)=0) (hT : Integrable (fun w : ι→F => ∑ i, (Matrix.gram ℝ w)⁻¹ i i) W) :
    let P := W.prod (Measure.pi (fun _ : ι=>μ))
    let Q := fun p : (ι→F)×(ι→Ω) => inverseGramQ p.1 (fun i=>f (p.2 i))
    Integrable Q P ∧ (∫ p, Q p ∂P) =
      (∫ x, f x^2 ∂μ) * ∫ w : ι→F, ∑ i, (Matrix.gram ℝ w)⁻¹ i i ∂W := by
  let Y := Measure.pi (fun _ : ι=>μ)
  let Q := fun p : (ι→F)×(ι→Ω) => inverseGramQ p.1 (fun i=>f (p.2 i))
  have hm : Measurable Q := measurable_inverseGramQ_joint.comp
    (measurable_fst.prodMk (Measurable.of_eval fun i => hfM.comp ((measurable_pi_apply i).comp measurable_snd)))
  have ht (w : ι→F) : (∫ v, Q (w,v) ∂Y) = (∫ x, f x^2 ∂μ)*∑ i, (Matrix.gram ℝ w)⁻¹ i i :=
    iid_inverseGramQ_mean w μ f hf hf2 h0
  have hpos (p : (ι→F)×(ι→Ω)) : 0 ≤ Q p := inverseGramQ_nonneg_all _ _
  have normQ (w : ι→F) (v : ι→Ω) : ‖Q (w,v)‖ = Q (w,v) := Real.norm_of_nonneg (hpos _)
  have hQ : Integrable Q (W.prod Y) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun w => integrable_iid_inverseGramQ w μ f hf hf2
    · simp_rw [normQ,ht]
      exact hT.const_mul _
  refine ⟨hQ,?_⟩
  change (∫ p, Q p ∂(W.prod Y)) = _
  rw [integral_prod _ hQ]
  simp_rw [ht]
  rw [integral_const_mul]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.iid_inverseGramQ_product_mean

````

## KiwiLean/S0006/SphericalGramMoment.lean

SHA256: 7a011d08a82a6b760b5bc1f251ffade5f43304f38eda35b2a5f4353a2512e848

````lean
import KiwiLean.S0006.GaussianGramLaw
import KiwiLean.S0006.AngularFullRank
import KiwiLean.S0006.ChiMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact spherical inverse Gram diagonal expectation, by de-normalizing
a genuine iid spherical-column matrix with independent chi radii. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

lemma inverseGramQ_single_eq_diag [DecidableEq J] (w : J→EuclideanSpace ℝ I) (i : J) :
    inverseGramQ w (Pi.single i (1:ℝ)) = (Matrix.gram ℝ w)⁻¹ i i := by
  rw [inverseGramQ,single_one_dotProduct,Matrix.mulVec_single_one]


theorem gaussianGram_single_mean {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    (∫ w, inverseGramQ w (Pi.single i (1:ℝ)) ∂gaussianColumns I (Fin (k+1))) =
      (((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ := by
  let h := EuclideanSpace.single i (1:ℝ)
  let μ := gaussianColumns I (Fin (k+1))
  let ν := chiSquaredLaw (Fintype.card I-k:ℕ)
  let e := (Pi.single i (1:ℝ) : Fin (k+1)→ℝ)
  have hm : 2<((Fintype.card I-k:ℕ):ℝ) := by exact_mod_cast (show 2<Fintype.card I-k by omega)
  have eqh : (fun j => h j)=e := rfl
  have H := gaussian_inverseGramQ_law (I:=I) (k:=k) (by omega) h
  have hn : ‖h‖=1 := by simp [h,PiLp.norm_single]
  rw [eqh,hn] at H
  simp only [one_pow,one_mul] at H
  have H' : μ.map (fun w => inverseGramQ w e) = ν.map (fun t => t⁻¹) := H
  calc _ = ∫ y, (id y : ℝ) ∂(μ.map (fun w => inverseGramQ w e)) :=
         (integral_map (measurable_inverseGramQ (F:=EuclideanSpace ℝ I) e).aemeasurable measurable_id.aestronglyMeasurable).symm
       _ = ∫ y, (id y : ℝ) ∂(ν.map (fun t => t⁻¹)) := by rw [H']
       _ = _ := by
         rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ=>t⁻¹) ν) measurable_id.aestronglyMeasurable]
         exact chiSquared_inverse_moment hm

theorem sphericalGram_diagonal_mean {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    (∫ w : Fin (k+1)→EuclideanSpace ℝ I, (Matrix.gram ℝ w)⁻¹ i i ∂gaussDirectionColumns I (Fin (k+1))) =
      ((Fintype.card I:ℝ)-2)/(((Fintype.card I-k:ℕ):ℝ)-2) := by
  let J := Fin (k+1)
  let e := (Pi.single i (1:ℝ) : J→ℝ)
  let W := gaussDirectionColumns I J
  let V := chiRadiusSqColumns I J
  let Q := fun w : J→EuclideanSpace ℝ I => inverseGramQ w e
  have hQ : Measurable Q := measurable_inverseGramQ e
  have hm : (2:ℝ)<Fintype.card I := by exact_mod_cast (show 2<Fintype.card I by omega)
  have hdiag : (∫ w, Q w ∂gaussianColumns I J) = (((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ :=
    gaussianGram_single_mean hk i
  have hr : (∫ r : J→ℝ, (r i)⁻¹ ∂V) = ((Fintype.card I:ℝ)-2)⁻¹ :=
    (integral_comp_eval (μ:=fun _ : J => chiSquaredLaw (Fintype.card I)) (i:=i)
      (f:=fun t : ℝ=> t⁻¹) (by fun_prop)).trans (chiSquared_inverse_moment hm)
  have hpos : ∀ᵐ p ∂W.prod V, ∀ j, 0<p.2 j :=
    (measurePreserving_snd (μ:=W) (ν:=V)).quasiMeasurePreserving.tendsto_ae
      (chiRadiusSqColumns_pos (I:=I) (J:=J))
  have hre : (fun p => Q (rebuildGauss p)) =ᵐ[W.prod V] (fun p => Q p.1 * (p.2 i)⁻¹) := by
    filter_upwards [hpos] with p hp
    change inverseGramQ (fun j => Real.sqrt (p.2 j) • p.1 j) e = _
    rw [inverseGramQ_scale_columns _ e _ (fun j => (Real.sqrt_pos.mpr (hp j)).ne')]
    have he : (fun j => e j / Real.sqrt (p.2 j)) = (Real.sqrt (p.2 i))⁻¹ • e := by
      funext j
      by_cases hj : j=i
      · subst j; simp [e,one_div]
      · simp [e,Pi.single_apply,Ne.symm hj]
    rw [he,inverseGramQ_smul_vector,inv_pow,Real.sq_sqrt (hp i).le,mul_comm]
  have hfac : (∫ w, Q w ∂W)*((Fintype.card I:ℝ)-2)⁻¹=(((Fintype.card I-k:ℕ):ℝ)-2)⁻¹ := by
    rw [← hr,←integral_prod_mul,←integral_congr_ae hre]
    rw [← gaussianColumns_reconstruction (I:=I) (J:=J),
      integral_map rebuildGauss_measurable.aemeasurable hQ.aestronglyMeasurable] at hdiag
    exact hdiag
  change (∫ w : J→EuclideanSpace ℝ I, (Matrix.gram ℝ w)⁻¹ i i ∂W) = _
  simp_rw [← inverseGramQ_single_eq_diag]
  change (∫ w, Q w ∂W)=_
  calc
    _ = ((∫ w, Q w ∂W)*((Fintype.card I:ℝ)-2)⁻¹)*((Fintype.card I:ℝ)-2) := by
      rw [mul_assoc,inv_mul_cancel₀ (show (Fintype.card I:ℝ)-2≠0 by linarith),mul_one]
    _ = _ := by rw [hfac,div_eq_mul_inv,mul_comm]


theorem sphericalGram_diagonal_integrable {k : ℕ} (hk : k+2 < Fintype.card I) (i : Fin (k+1)) :
    Integrable (fun w : Fin (k+1)→EuclideanSpace ℝ I => (Matrix.gram ℝ w)⁻¹ i i)
      (gaussDirectionColumns I (Fin (k+1))) := by
  apply Integrable.of_integral_ne_zero
  rw [sphericalGram_diagonal_mean hk i]
  apply div_ne_zero
  · apply sub_ne_zero.mpr; exact_mod_cast (show Fintype.card I ≠ 2 by omega)
  · apply sub_ne_zero.mpr; exact_mod_cast (show Fintype.card I-k ≠ 2 by omega)

theorem sphericalGram_trace_integrable {k : ℕ} (hk : k+2 < Fintype.card I) :
    Integrable (fun w : Fin (k+1)→EuclideanSpace ℝ I => ∑ i, (Matrix.gram ℝ w)⁻¹ i i)
      (gaussDirectionColumns I (Fin (k+1))) :=
  integrable_finsetSum _ (fun i _ => sphericalGram_diagonal_integrable hk i)

theorem sphericalGram_trace_mean {k : ℕ} (hk : k+2 < Fintype.card I) :
    (∫ w : Fin (k+1)→EuclideanSpace ℝ I, (∑ i, (Matrix.gram ℝ w)⁻¹ i i) ∂gaussDirectionColumns I (Fin (k+1))) =
      (k+1:ℝ)*(((Fintype.card I:ℝ)-2)/(((Fintype.card I-k:ℕ):ℝ)-2)) := by
  rw [integral_finsetSum _ (fun i _ => sphericalGram_diagonal_integrable hk i)]
  simp [sphericalGram_diagonal_mean hk]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.sphericalGram_diagonal_mean
#print axioms KiwiLean.S0006.sphericalGram_trace_mean

````

## KiwiLean/S0006/GramPerturbationEndpoint.lean

SHA256: a0d1fb97653a26e6ec297574f9f1e4b7efa11f7624a700bebc526bc5aa614236

````lean
import KiwiLean.S0006.GramCoupling
import KiwiLean.S0006.ChiIntegrability
import KiwiLean.S0006.QuadraticIntegrability
import KiwiLean.S0006.SphericalGramMoment

/-! Integrated reciprocal-radius perturbation at the manuscript scale.
The comparison uses the physical and Gaussian random variables on one
explicit probability space, valid uniformly for every codimension ≥3. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]

noncomputable def coupledOriginalQ (p : GramSample I J) : ℝ := inverseGramQ p.1 (slopeCoordinates p)
noncomputable def coupledGaussianQ (p : GramSample I J) : ℝ :=
  (Fintype.card I:ℝ) * inverseGramQ (coupledGauss p) (slopeCoordinates p)

theorem measurable_coupledOriginalQ : Measurable (coupledOriginalQ (I:=I) (J:=J)) :=
  measurable_inverseGramQ_joint.comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_coupledGaussianQ : Measurable (coupledGaussianQ (I:=I) (J:=J)) := by
  let R (p : GramSample I J) := chiCoordinates p
  have mR : Measurable R := Measurable.of_eval fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have mG : Measurable (coupledGauss (I:=I) (J:=J)) := rebuildGauss_measurable.comp (measurable_fst.prodMk mR)
  exact (measurable_inverseGramQ_joint.comp (mG.prodMk
    (Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))).const_mul _

theorem gramCoupling_L1_error {k : ℕ} (hk : k+2<Fintype.card I) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x^2) μ) (hc : (∫ x, x ∂μ)=0) :
    let m : ℝ := Fintype.card I
    let d : ℝ := (Fintype.card I-k:ℕ)
    let P := gramCoupling I (Fin (k+1)) μ
    let err := fun p : GramSample I (Fin (k+1)) => |coupledOriginalQ p - coupledGaussianQ p|
    Integrable err P ∧
      (∫ p, err p ∂P) ≤ (2*Real.sqrt (2/(m-2))+2/(m-2))*
        ((∫ x : ℝ, x^2 ∂μ)*((k+1:ℝ)*((m-2)/(d-2)))) := by
  let J := Fin (k+1)
  let m : ℝ := Fintype.card I
  let d : ℝ := (Fintype.card I-k:ℕ)
  let W := gaussDirectionColumns I J
  let V := chiSquaredLaw m
  let P := gramCoupling I J μ
  let f (z : ℝ×ℝ) := z.1
  let g (r : ℝ) := chiRadiusFactor m r - 1
  let b (z : ℝ×ℝ) := z.1*g z.2
  let h (p : GramSample I J) := slopeCoordinates p
  let δ (p : GramSample I J) := fun i=>b (p.2 i)
  let B (p : GramSample I J) := inverseGramQ p.1 (δ p)
  let A (p : GramSample I J) := inverseGramQ p.1 (h p)
  let c := 2/(m-2)
  have hm : 2<m := by exact_mod_cast (show 2<Fintype.card I by omega)
  have hd : 2<d := by exact_mod_cast (show 2<Fintype.card I-k by omega)
  have hc' : 0<c := by dsimp [c]; positivity
  let : IsProbabilityMeasure V := chiSquaredLaw_card_probability (I:=I)
  have hi := integrable_of_measurable_sq measurable_id hμ
  have hf : Integrable f (μ.prod V) := hi.comp_fst V
  have hf2 : Integrable (fun z=>f z^2) (μ.prod V) := hμ.comp_fst V
  have hf0 : (∫ z, f z ∂μ.prod V)=0 := by
    change (∫ z : ℝ×ℝ, id z.1 ∂μ.prod V)=0
    rw [integral_fun_fst,probReal_univ,one_smul]; exact hc
  have hf2e : (∫ z, f z^2 ∂μ.prod V)=(∫ x : ℝ, x^2 ∂μ) := by
    exact (integral_fun_fst (ν:=V) (μ:=μ) (fun x : ℝ=>x^2)).trans (by simp)
  have mG : Measurable g := (measurable_chiRadiusFactor m).sub measurable_const
  have hg2 : Integrable (fun x => g x^2) V := chiRadiusFactor_error_integrable_sq hm
  have hg := integrable_of_measurable_sq mG hg2
  have hb : Integrable b (μ.prod V) := hi.mul_prod hg
  have hb2 : Integrable (fun z => b z^2) (μ.prod V) := by
    simpa only [b,mul_pow] using hμ.mul_prod hg2
  have hb0 : (∫ z, b z ∂μ.prod V)=0 := by
    change (∫ z : ℝ×ℝ, id z.1 * g z.2 ∂μ.prod V)=0
    rw [integral_prod_mul]; change (∫ x, x ∂μ) * _=0; rw [hc,zero_mul]
  have hb2e : (∫ z, b z^2 ∂μ.prod V)=(∫ x : ℝ, x^2 ∂μ)*(∫ r, g r^2 ∂V) := by
    simpa only [b,mul_pow] using (integral_prod_mul (μ:=μ) (ν:=V) (fun x : ℝ=>x^2) (fun r=>g r^2))
  have hT := sphericalGram_trace_integrable (I:=I) hk
  obtain ⟨intA,eqA⟩ := iid_inverseGramQ_product_mean W (μ.prod V) f measurable_fst hf hf2 hf0 hT
  obtain ⟨intB,eqB⟩ := iid_inverseGramQ_product_mean W (μ.prod V) b
    (measurable_fst.mul (mG.comp measurable_snd)) hb hb2 hb0 hT
  change Integrable A P at intA
  change Integrable B P at intB
  change (∫ p, A p ∂P)=_ at eqA
  change (∫ p, B p ∂P)=_ at eqB
  rw [hf2e,sphericalGram_trace_mean hk] at eqA
  rw [hb2e,sphericalGram_trace_mean hk] at eqB
  have rel : (∫ p, B p ∂P) ≤ c*(∫ p, A p ∂P) := by
    rw [eqA,eqB]
    have hbnd : (∫ r, g r^2 ∂V)≤c := reciprocal_chi_error_bound hm
    have aux : 0 ≤ (∫ x : ℝ, x^2 ∂μ) := integral_nonneg fun _=>sq_nonneg _
    have ht : 0 ≤ (k+1:ℝ)*((m-2)/(d-2)) := by positivity
    calc _ ≤ ((∫ x : ℝ, x^2 ∂μ)*c)*((k+1:ℝ)*((m-2)/(d-2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd aux) ht
         _ = _ := by ring
  have himp := gramCoupling_direction_slope (I:=I) (J:=J) μ
  have hw : ∀ᵐ p ∂P, LinearIndependent ℝ p.1 :=
    ((measurePreserving_fst (μ:=W)).comp himp).quasiMeasurePreserving.ae
      (directionColumns_linearIndependent (k+1) (by omega))
  have hrp : ∀ᵐ p ∂P, ∀ i, 0<chiCoordinates p i := by
    have s := gramCoupling_split (I:=I) (J:=J) μ
    exact (measurePreserving_snd.comp (measurePreserving_snd.comp s)).quasiMeasurePreserving.ae
      (chiRadiusSqColumns_pos (I:=I) (J:=J))
  have heq : (fun p => inverseGramQ p.1 (h p + δ p)) =ᵐ[P] (coupledGaussianQ (I:=I) (J:=J)) := by
    filter_upwards [hrp] with p hp
    have hsum : h p+δ p = fun i => Real.sqrt m*h p i/Real.sqrt (chiCoordinates p i) := by
      funext i
      change (p.2 i).1 + (p.2 i).1*(Real.sqrt m/Real.sqrt (p.2 i).2-1) = Real.sqrt m*(p.2 i).1/Real.sqrt (p.2 i).2
      ring
    rw [hsum]
    exact inverseGramQ_chi_normalization p.1 (h p) _ (fun i => (Real.sqrt_pos.mpr (hp i)).ne') (by linarith : 0≤m)
  have ae' : (fun p => |inverseGramQ p.1 (h p+δ p)-A p|) =ᵐ[P]
    (fun p => |coupledOriginalQ p - coupledGaussianQ p|) := by
    filter_upwards [heq] with p hp; rw [hp,abs_sub_comm]; rfl
  have bound := mean_inverseGramQ_relative P (fun p=>p.1) h δ hw intA intB hc' rel
  rw [integral_congr_ae ae',eqA] at bound
  refine ⟨?_,bound⟩
  apply (((intA.const_mul (1:ℝ)).add (intB.const_mul (1+(1:ℝ)⁻¹)))).mono'
    ((measurable_coupledOriginalQ.sub measurable_coupledGaussianQ).abs.aestronglyMeasurable)
  filter_upwards [hw,ae'] with p hp hval
  change ‖|coupledOriginalQ p-coupledGaussianQ p|‖ ≤ 1*A p+(1+(1:ℝ)⁻¹)*B p
  rw [Real.norm_eq_abs,abs_abs,←hval]
  exact inverseGramQ_young _ hp _ _ (by norm_num : (0:ℝ)<1)

theorem gramCoupling_L1_error_nat (l : ℕ) (hl : 0<l) (hlm : l+2≤Fintype.card I)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x^2) μ)
    (hc : (∫ x, x ∂μ)=0) :
    let m : ℝ := Fintype.card I
    let d : ℝ := (Fintype.card I+1-l:ℕ)
    let P := gramCoupling I (Fin l) μ
    let err := fun p : GramSample I (Fin l) => |coupledOriginalQ p - coupledGaussianQ p|
    Integrable err P ∧
      (∫ p, err p ∂P) ≤ (2*Real.sqrt (2/(m-2))+2/(m-2))*
        ((∫ x : ℝ, x^2 ∂μ)*((l:ℝ)*((m-2)/(d-2)))) := by
  cases l with
  | zero => omega
  | succ k =>
    dsimp only
    rw [show Fintype.card I+1-(k+1)=Fintype.card I-k by omega, Nat.cast_succ]
    exact gramCoupling_L1_error (by omega) μ hμ hc

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gramCoupling_L1_error

````

## KiwiLean/S0006/CrossoverComparisonAssembly.lean

SHA256: f8c5bfc4ef15696854435966168faeb0e896b5f32b1f2fa251189cec8dadb793

````lean
import KiwiLean.S0006.CrossoverAssemblyBasics
import KiwiLean.S0006.Dec23SlopeCoordinates
import KiwiLean.S0006.GramErrorScale
import KiwiLean.S0006.GramPerturbationEndpoint
import KiwiLean.S0006.PhysicalPolar

/-! # Transferring the near-convex section comparison to the physical law

The physical sample span, the Gaussian comparison, and their quantitative
coupling are assembled here in dependency order. In particular, if the
ambient dimension is `n` and the sample size is `l`, the auxiliary chi
variable has `n-l` degrees of freedom and the normalized numerator contains
the exact `(n-1)/n` prefactor. No independent product law is assumed for
the actual section statistic. -/


/-! Exact equality of the original iid uniform-volume section-convexity
probability and the physical inverse-Gram sublevel probability under the
one actual Gaussian-polar coupling. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set WithLp Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

noncomputable def sectionConvProbability (n l : ℕ) (α : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin l => uniformIn (crossoverAmbientBody (EuclideanSpace ℝ (Fin (n-1))) α)))
    (crossoverSectionEvent α (Fin l))

theorem sectionConvProbability_eq_coupling (n l : ℕ) (hn : 2≤n) (hl : 2≤l)
    (hl' : l≤n-1) (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    sectionConvProbability n l α =
      (gramCoupling (Fin (n-1)) (Fin l) (physicalSlopeLaw (Fin (n-1)) α))
        {p | inverseGramQ p.1 (slopeCoordinates p)≤1/(2*α-1)} := by
  let I := Fin (n-1)
  let J := Fin l
  let _ : Nonempty I := ⟨⟨0,by dsimp [I]; omega⟩⟩
  let μ := physicalSlopeLaw I α
  let M := Measure.pi (fun _ : J => crossoverPhysLaw I α)
  let W := gaussDirectionColumns I J
  let H := physicalSlopeColumns I J α
  let σ : (J→ℝ × EuclideanSpace ℝ I) → (J→EuclideanSpace ℝ I) × (J→ℝ) :=
    fun p => (fun i => radialDirection (p i).2,fun i => sampleSlope (p i))
  have hσ : Measurable σ := by
    dsimp [σ]
    unfold sampleSlope radialDirection
    fun_prop
  let _ : IsProbabilityMeasure (crossoverPhysLaw I α) := crossoverVolume_prob α (by linarith) ha1
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (by unfold sampleSlope; fun_prop : AEMeasurable sampleSlope (crossoverPhysLaw I α))).mpr inferInstance
  let _ : IsProbabilityMeasure H := by
    change IsProbabilityMeasure (Measure.pi (fun _ : J => μ))
    infer_instance
  have he : M.map σ = W.prod H := crossover_sample_split α (by linarith) ha1
  have hW : ∀ᵐ w ∂W, LinearIndependent ℝ w := directionColumns_linearIndependent (I:=I) l (by simpa [I] using hl')
  have hp : ∀ᵐ q ∂W.prod H, LinearIndependent ℝ q.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [(measurePreserving_fst (μ:=W) (ν:=H)).map_eq]
    exact hW
  have hLImap : ∀ᵐ q ∂M.map σ, LinearIndependent ℝ q.1 := by rw [he]; exact hp
  have hLI : ∀ᵐ p ∂M, LinearIndependent ℝ (fun i => radialDirection (p i).2) :=
    ae_of_ae_map hσ.aemeasurable hLImap
  unfold sectionConvProbability
  rw [crossover_event_measure_eq (F:=EuclideanSpace ℝ I) α ha ha1 (by simpa [J] using hl) hLI]
  let R : Set ((J→EuclideanSpace ℝ I) × (J→ℝ)) :=
    {q | inverseGramQ q.1 q.2≤1/(2*α-1)}
  have hr : MeasurableSet R := measurableSet_le measurable_inverseGramQ_joint measurable_const
  change M (σ ⁻¹' R) = _
  let K := gramCoupling_direction_slope (I:=I) (J:=J) μ
  calc M (σ ⁻¹' R) = (M.map σ) R := (Measure.map_apply hσ hr).symm
       _ = (W.prod H) R := by rw [he]
       _ = (gramCoupling I J μ) ((fun p => (p.1,slopeCoordinates p)) ⁻¹' R) := by
         rw [← K.map_eq,Measure.map_apply K.measurable hr]
       _ = _ := rfl

#print axioms sectionConvProbability_eq_coupling
end KiwiLean.S0006

/-! Exact finite comparison of the original sample span with its Gaussian
coupling, the actual quartic slope law, and the dimension-uniform L¹ error. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

abbrev NearSample (n l : ℕ) := GramSample (Fin (n-1)) (Fin l)
noncomputable def nearCoupling (n l : ℕ) (κ : ℝ) : Measure (NearSample n l) :=
  gramCoupling (Fin (n-1)) (Fin l) (Quartic.oneSlope n κ)
noncomputable def nearScale (n l : ℕ) : ℝ := (l:ℝ)*Real.sqrt n/((n-l:ℕ):ℝ)
noncomputable def nearQ (n l : ℕ) (p : NearSample n l) : ℝ :=
  coupledOriginalQ p / nearScale n l
noncomputable def nearQgauss (n l : ℕ) (p : NearSample n l) : ℝ :=
  coupledGaussianQ p / nearScale n l
noncomputable def nearThreshold (n l : ℕ) (κ : ℝ) : ℝ := ((n-l:ℕ):ℝ)/(2*κ*l)

lemma physicalSlopeLaw_eq_oneSlope (n : ℕ) (κ : ℝ) :
    physicalSlopeLaw (Fin (n-1)) (Quartic.alphaN n κ) = Quartic.oneSlope n κ := rfl
lemma nearScale_pos {n l : ℕ} (hn : 0<n) (hl : 0<l) (hd : l<n) : 0<nearScale n l := by
  unfold nearScale
  exact div_pos (mul_pos (Nat.cast_pos.mpr hl) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    (Nat.cast_pos.mpr (by omega))
lemma nearAlpha_lt_one {n : ℕ} (hn : 16≤n) {κ : ℝ} (hκ : κ≤1) :
    Quartic.alphaN n κ<1 := by
  have hn' : 16≤(n:ℝ) := by exact_mod_cast hn
  have hs : 4≤Real.sqrt (n:ℝ) := by
    calc (4:ℝ) = Real.sqrt 16 := by norm_num
         _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'
  unfold Quartic.alphaN
  have h := (div_lt_iff₀ (by linarith : 0<Real.sqrt (n:ℝ))).mpr
    (show κ<(1/2:ℝ)*Real.sqrt n by linarith)
  linarith
lemma nearAlpha_gt_half {n : ℕ} (hn : 16≤n) {κ : ℝ} (hκ : 0<κ) :
    1/2<Quartic.alphaN n κ := by
  exact lt_add_of_pos_right _ (div_pos hκ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))

theorem nearCoupling_prob {n l : ℕ} (hn : 16≤n) {κ : ℝ} (hk : κ∈Icc 0 1) :
    IsProbabilityMeasure (nearCoupling n l κ) := by
  have hn' : 0<n-1 := by omega
  let _ : Nonempty (Fin (n-1)) := ⟨⟨0,hn'⟩⟩
  letI : IsProbabilityMeasure (Quartic.oneSlope n κ) := Quartic.oneSlope_probability hn hk
  unfold nearCoupling
  infer_instance

theorem sectionConvProbability_normalized {n l : ℕ} (hn : 16≤n) (hl : 2≤l)
    (hd : l+3≤n) {κ : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) :
    sectionConvProbability n l (Quartic.alphaN n κ) =
      (nearCoupling n l κ) {p | nearQ n l p≤nearThreshold n l κ} := by
  rw [sectionConvProbability_eq_coupling n l (by omega) hl (by omega)
    _ (nearAlpha_gt_half hn hκ) (nearAlpha_lt_one hn hκ1),physicalSlopeLaw_eq_oneSlope]
  change nearCoupling n l κ {p | coupledOriginalQ p≤1/(2*Quartic.alphaN n κ-1)} =
    nearCoupling n l κ {p | nearQ n l p≤nearThreshold n l κ}
  have hb : 0<nearScale n l := nearScale_pos (by omega) (by omega) (by omega)
  have he : nearThreshold n l κ*nearScale n l=1/(2*Quartic.alphaN n κ-1) := by
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hd' : 0<((n-l:ℕ):ℝ) := by exact_mod_cast (show 0<n-l by omega)
    have hα : 2*Quartic.alphaN n κ-1=2*κ/Real.sqrt n := by
      unfold Quartic.alphaN
      ring
    rw [hα]
    unfold nearThreshold nearScale
    field_simp [hκ.ne',hs.ne',hl'.ne',hd'.ne'] <;> ring
  congr 1
  ext p
  change coupledOriginalQ p≤1/(2*Quartic.alphaN n κ-1) ↔
    coupledOriginalQ p/nearScale n l≤nearThreshold n l κ
  rw [div_le_iff₀ hb,he]

theorem near_normalized_L1 {n l : ℕ} (hn : 16≤n) (hl : 2≤l) (hd : l+3≤n)
    {κ : ℝ} (hk : κ∈Icc 0 1) :
    Integrable (fun p : NearSample n l => |nearQ n l p-nearQgauss n l p|) (nearCoupling n l κ) ∧
    (∫ p, |nearQ n l p-nearQgauss n l p| ∂nearCoupling n l κ) ≤
      3*(4*(∫ u, Quartic.majorant 1 u))*gramRelErr ((n-1:ℕ):ℝ) := by
  let I := Fin (n-1)
  let _ : Nonempty I := ⟨⟨0,by dsimp [I]; omega⟩⟩
  let μ := Quartic.oneSlope n κ
  letI : IsProbabilityMeasure μ := Quartic.oneSlope_probability hn hk
  have hh := gramCoupling_L1_error_nat (I:=I) l (by omega)
      (by simpa only [I,Fintype.card_fin] using (show l+2≤n-1 by omega))
      μ (Quartic.integrable_slope_sq hn hk) (Quartic.slope_integral_zero n κ)
  have hb : 0<nearScale n l := nearScale_pos (by omega) (by omega) (by omega)
  have hfun : (fun p : NearSample n l => |nearQ n l p-nearQgauss n l p|) =
      fun p => |coupledOriginalQ p-coupledGaussianQ p|/nearScale n l := by
    funext p
    rw [nearQ,nearQgauss,←sub_div,abs_div,abs_of_pos hb]
  rw [hfun]
  refine ⟨hh.1.div_const _,?_⟩
  rw [integral_div]
  let C := 4*(∫ u, Quartic.majorant 1 u)
  let V := ∫ t : ℝ, t^2 ∂μ
  have hV0 : 0≤V := integral_nonneg (fun _ => sq_nonneg _)
  have hV : Real.sqrt (n:ℝ)*V≤C := by
    have H := Quartic.physical_variance_bound hn hk
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    change V≤C/Real.sqrt (n:ℝ) at H
    exact (by rw [mul_comm]; exact (le_div_iff₀ hs).mp H)
  have hm : 2<((n-1:ℕ):ℝ) := by exact_mod_cast (show 2<n-1 by omega)
  have hmn : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast (show n-1≤n by omega)
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 3≤((n-l:ℕ):ℝ) := by exact_mod_cast (show 3≤n-l by omega)
  have he := hh.2
  simp only [I,Fintype.card_fin,show n-1+1-l=n-l by omega] at he
  exact normalized_gram_error_bound (Nat.cast_pos.mpr (by omega) : 0<(n:ℝ)) hm hmn hl' hd' hV0 hV he

#print axioms sectionConvProbability_normalized
#print axioms near_normalized_L1
end KiwiLean.S0006

/-! The exact normalized comparison distribution has the empirical
squared-slope statistic and an independent chi-square radius. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

noncomputable def nearEmpirical (n l : ℕ) (h : Fin l→ℝ) : ℝ :=
  Real.sqrt (n:ℝ)*‖toLp 2 h‖^2/l

noncomputable def nearChiProduct (n l : ℕ) (κ : ℝ) : Measure ((Fin l→ℝ)×ℝ) :=
  (Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ)).prod (chiSquaredLaw (n-l:ℕ))

noncomputable def nearRatio (n l : ℕ) (p : (Fin l→ℝ)×ℝ) : ℝ :=
  (((n-1:ℕ):ℝ)/(n:ℝ))*nearEmpirical n l p.1/(p.2/((n-l:ℕ):ℝ))

theorem nearQgauss_measurable (n l : ℕ) (hn : 2≤n) : Measurable (nearQgauss n l) := by
  let _ : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  unfold nearQgauss
  exact measurable_coupledGaussianQ.div_const _

theorem nearQ_measurable (n l : ℕ) (hn : 2≤n) : Measurable (nearQ n l) := by
  let _ : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  unfold nearQ
  exact measurable_coupledOriginalQ.div_const _

theorem normalized_gaussian_comparison_law {n l : ℕ} (hn : 16≤n) (hl : 2≤l)
    (hd : l+3≤n) {κ : ℝ} (hk : κ∈Icc 0 1) :
    (nearCoupling n l κ).map (nearQgauss n l) =
      (nearChiProduct n l κ).map (nearRatio n l) := by
  let I := Fin (n-1)
  let J := Fin l
  let _ : Nonempty I := ⟨⟨0,by dsimp [I]; omega⟩⟩
  let μ := Quartic.oneSlope n κ
  letI : IsProbabilityMeasure μ := Quartic.oneSlope_probability hn hk
  let P := nearCoupling n l κ
  let rawQ : NearSample n l→ℝ := fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)
  let scaleQ : ℝ→ℝ := fun q => ((n-1:ℕ):ℝ)*q/nearScale n l
  have hmraw : Measurable rawQ := measurable_inverseGramQ_joint.comp
    (measurable_swap.comp (gramCoupling_gaussian_slope (I:=I) (J:=J) μ).measurable)
  have hmscale : Measurable scaleQ := by dsimp [scaleQ]; fun_prop
  have he : nearQgauss n l = scaleQ ∘ rawQ := by
    funext p
    simp [nearQgauss, coupledGaussianQ,scaleQ,rawQ]
  have h := gramCoupling_inverseChi_law_nat (I:=I) l (by omega)
    (by simpa only [I,Fintype.card_fin] using (show l≤n-1 by omega)) μ
  dsimp only [I] at h
  have hcard : Fintype.card (Fin (n-1))+1-l=n-l := by simp only [Fintype.card_fin]; omega
  rw [hcard] at h
  change P.map rawQ = (nearChiProduct n l κ).map
    (fun p => ‖toLp 2 p.1‖^2*p.2⁻¹) at h
  have hmχ : Measurable (fun p : (Fin l→ℝ)×ℝ => ‖toLp 2 p.1‖^2*p.2⁻¹) := by fun_prop
  rw [he,← Measure.map_map hmscale hmraw,h,Measure.map_map hmscale hmχ]
  congr 1
  funext p
  exact normalized_inverseChi_value (Nat.cast_pos.mpr (by omega) : 0<(n:ℝ))
    (Nat.cast_pos.mpr (by omega) : 0<(l:ℝ)) (Nat.cast_pos.mpr (by omega) : 0<((n-l:ℕ):ℝ))

/-- The normalized Gaussian slope energy is exactly the raw sum-of-squares
observable in the physical-slope law. This identity includes empty samples. -/
lemma nearEmpirical_eq_energy (n l : ℕ) (h : Fin l→ℝ) :
    nearEmpirical n l h = (∑ i, h i^2)/((l:ℝ)/Real.sqrt n) := by
  unfold nearEmpirical
  rw [EuclideanSpace.real_norm_sq_eq,div_div_eq_mul_div]
  exact congrArg (fun x : ℝ => x/l) (mul_comm _ _)

theorem nearEmpirical_eq_avgSq (n l : ℕ) (w : Fin l→Quartic.XSpace n) :
    nearEmpirical n l (fun i => (w i).1/‖(w i).2‖) = Quartic.avgSq n l w := by
  rw [Quartic.avgSq_eq_slopeEnergy,nearEmpirical_eq_energy]

#print axioms normalized_gaussian_comparison_law
#print axioms nearEmpirical_eq_avgSq
end KiwiLean.S0006

/-! Transfer the actual iid physical-slope LLN to the exact product space
of slopes and chi radii. Invalid small parameters are replaced by zero
measure only to simplify statements about eventually-valid sequences. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology

def CrossoverValid (n l : ℕ) (κ : ℝ) : Prop :=
  16≤n ∧ 2≤l ∧ l+3≤n ∧ 0<κ ∧ κ≤1

noncomputable instance crossoverValidDecidable (n l : ℕ) (κ : ℝ) :
    Decidable (CrossoverValid n l κ) := by
  unfold CrossoverValid
  infer_instance

lemma crossoverCodim_pos {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ) :
    0<((n-l:ℕ):ℝ) := Nat.cast_pos.mpr (by have hd := h.2.2.1; omega)

lemma crossoverChi_probability {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ) :
    IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := by
  unfold chiSquaredLaw
  exact isProbabilityMeasure_gammaMeasure (div_pos (crossoverCodim_pos h) (by norm_num)) (by norm_num)

noncomputable def safeNearChiProduct (n l : ℕ) (κ : ℝ) : Measure ((Fin l→ℝ)×ℝ) :=
  if CrossoverValid n l κ then nearChiProduct n l κ else 0

lemma nearChiProduct_probability {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ) :
    IsProbabilityMeasure (nearChiProduct n l κ) := by
  letI : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  letI : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  unfold nearChiProduct
  infer_instance

instance safeNearChiProduct_finite (n l : ℕ) (κ : ℝ) :
    IsFiniteMeasure (safeNearChiProduct n l κ) := by
  unfold safeNearChiProduct
  split_ifs with h
  · letI : IsProbabilityMeasure (nearChiProduct n l κ) := nearChiProduct_probability h
    infer_instance
  · infer_instance

noncomputable def quarticM (a : ℝ) : ℝ :=
  (∫ u, Quartic.limitKernel 1 a u)/(∫ u, Quartic.limitKernel 0 a u)

theorem nearEmpirical_slope_prob_limit {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => (safeNearChiProduct n (l n) (ks n)).real
      {p | ε≤|nearEmpirical n (l n) p.1-quarticM a|}) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ks n∈Icc 0 1 :=
    hv.mono fun n h => ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  have H := Quartic.empirical_slope_coordinates hk hb hl hε
  have Hr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
  rw [ENNReal.toReal_zero] at Hr
  refine Hr.congr' ?_
  filter_upwards [hv] with n hn
  letI : IsProbabilityMeasure (chiSquaredLaw (n-l n:ℕ)) := crossoverChi_probability hn
  let A : Set (Fin (l n)→ℝ) :=
    {h | ε≤|(∑ i, h i^2)/((l n:ℝ)/Real.sqrt n)-quarticM a|}
  have he : {p : (Fin (l n)→ℝ)×ℝ | ε≤|nearEmpirical n (l n) p.1-quarticM a|} =
      A ×ˢ (univ : Set ℝ) := by
    ext ⟨p,x⟩
    simp [A,nearEmpirical_eq_energy]
  change ((Measure.pi (fun _ : Fin (l n) => Quartic.oneSlope n (ks n))) A).toReal = _
  simp only [safeNearChiProduct,if_pos hn,he,nearChiProduct,measureReal_def,
    Measure.prod_prod,measure_univ,mul_one]

theorem nearNumerator_prob_limit {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => (safeNearChiProduct n (l n) (ks n)).real
      {p | ε≤|(((n-1:ℕ):ℝ)/(n:ℝ))*nearEmpirical n (l n) p.1-quarticM a|})
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hr := h1.sub hi
  have hc : Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    rw [sub_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have hn' : 0<(n:ℝ) := by positivity
    field_simp [hn'.ne'] <;> ring
  exact scale_probability_limit (fun n => safeNearChiProduct n (l n) (ks n))
    (fun n p => nearEmpirical n (l n) p.1) (quarticM a)
    (fun n => ((n-1:ℕ):ℝ)/(n:ℝ)) hc
    (fun δ hδ => nearEmpirical_slope_prob_limit hk hl hv hδ) ε hε

#print axioms nearNumerator_prob_limit
end KiwiLean.S0006

/-! Final coupling transfer: actual section probability follows the
Gaussian comparison at a moving threshold, with a proved vanishing L¹
error uniformly including fixed codimension. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

noncomputable def safeNearCoupling (n l : ℕ) (κ : ℝ) : Measure (NearSample n l) :=
  if CrossoverValid n l κ then nearCoupling n l κ else 0

instance safeNearCoupling_finite (n l : ℕ) (κ : ℝ) :
    IsFiniteMeasure (safeNearCoupling n l κ) := by
  unfold safeNearCoupling
  split_ifs with h
  · letI : IsProbabilityMeasure (nearCoupling n l κ) :=
      nearCoupling_prob h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
    infer_instance
  · infer_instance

noncomputable def comparisonCDF (n l : ℕ) (κ s : ℝ) : ℝ :=
  (safeNearCoupling n l κ).real {p | nearQgauss n l p≤s}

noncomputable def comparisonError (n l : ℕ) (κ : ℝ) : ℝ :=
  ∫ p, |nearQ n l p-nearQgauss n l p| ∂safeNearCoupling n l κ

theorem comparisonError_tendsto {l : ℕ→ℕ} {ks : ℕ→ℝ}
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n)) :
    Tendsto (fun n => comparisonError n (l n) (ks n)) atTop (𝓝 0) := by
  let C := 4*(∫ u, Quartic.majorant 1 u)
  have hm : Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b+1,fun n hn => by omega⟩)
  have H := (gramRelErr_tendsto_zero hm).const_mul (3*C)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [hv] with n hn
  simp only [comparisonError,safeNearCoupling,if_pos hn,C]
  exact (near_normalized_L1 hn.1 hn.2.1 hn.2.2.1 ⟨hn.2.2.2.1.le,hn.2.2.2.2⟩).2

lemma comparisonCDF_monotone (n l : ℕ) (κ : ℝ) : Monotone (comparisonCDF n l κ) := by
  intro a b hab
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  exact le_trans hw hab

theorem section_limit_of_local_comparison {l : ℕ→ℕ} {ks : ℕ→ℝ}
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n))
    {t : ℝ} (ht : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 t))
    (F : ℝ→ℝ) (hF : ContinuousAt F t)
    (hg : ∃ ρ>0, ∀ s, dist s t<ρ →
      Tendsto (fun n => comparisonCDF n (l n) (ks n) s) atTop (𝓝 (F s))) :
    Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal)
      atTop (𝓝 (F t)) := by
  let p n := (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal
  let e n := comparisonError n (l n) (ks n)
  let tN n := nearThreshold n (l n) (ks n)
  let g n s := comparisonCDF n (l n) (ks n) s
  apply cdf_limit_moving_threshold p e tN g F t ht (comparisonError_tendsto hv) hF hg
    (fun n => comparisonCDF_monotone n (l n) (ks n))
  · intro δ hδ
    filter_upwards [hv] with n hn
    rcases hn with ⟨hn,hl,hd,hκ,hκ'⟩
    have v : CrossoverValid n (l n) (ks n) := ⟨hn,hl,hd,hκ,hκ'⟩
    let P := nearCoupling n (l n) (ks n)
    letI : IsProbabilityMeasure P := nearCoupling_prob (l:=l n) hn ⟨hκ.le,hκ'⟩
    have hQ := sectionConvProbability_normalized hn hl hd hκ hκ'
    have hI := (near_normalized_L1 hn hl hd ⟨hκ.le,hκ'⟩).1
    have hL := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => abs_nonneg _)
    have hnn : 0≤∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P :=
      integral_nonneg (fun _ => abs_nonneg _)
    have hB := sublevel_perturbation_reverse_real P (nearQ n (l n)) (nearQgauss n (l n))
      (nearQ_measurable n (l n) (by omega)) (nearQgauss_measurable n (l n) (by omega))
      (tN n) δ hδ (by rw [← hL]; exact ENNReal.ofReal_ne_top)
    rw [← hL,ENNReal.toReal_ofReal hnn] at hB
    change P.real {w | nearQgauss n (l n) w≤tN n-δ} ≤
      P.real {w | nearQ n (l n) w≤tN n}+ (∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P)/δ at hB
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,if_pos v,hQ,measureReal_def] using hB
  · intro δ hδ
    filter_upwards [hv] with n hn
    rcases hn with ⟨hn,hl,hd,hκ,hκ'⟩
    have v : CrossoverValid n (l n) (ks n) := ⟨hn,hl,hd,hκ,hκ'⟩
    let P := nearCoupling n (l n) (ks n)
    letI : IsProbabilityMeasure P := nearCoupling_prob (l:=l n) hn ⟨hκ.le,hκ'⟩
    have hQ := sectionConvProbability_normalized hn hl hd hκ hκ'
    have hI := (near_normalized_L1 hn hl hd ⟨hκ.le,hκ'⟩).1
    have hL := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => abs_nonneg _)
    have hnn : 0≤∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P :=
      integral_nonneg (fun _ => abs_nonneg _)
    have hB := sublevel_perturbation_bound_real P (nearQ n (l n)) (nearQgauss n (l n))
      (nearQ_measurable n (l n) (by omega)) (nearQgauss_measurable n (l n) (by omega))
      (tN n) δ hδ (by rw [← hL]; exact ENNReal.ofReal_ne_top)
    rw [← hL,ENNReal.toReal_ofReal hnn] at hB
    change P.real {w | nearQ n (l n) w≤tN n} ≤
      P.real {w | nearQgauss n (l n) w≤tN n+δ}+ (∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P)/δ at hB
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,if_pos v,hQ,measureReal_def] using hB

#print axioms comparisonError_tendsto
#print axioms section_limit_of_local_comparison
end KiwiLean.S0006

/-! Exact Gaussian comparison CDF converges by transferring the physical
empirical numerator law and the chi-square survival law to their product. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

lemma comparisonCDF_eq_ratio {n l : ℕ} {κ s : ℝ} (h : CrossoverValid n l κ) :
    comparisonCDF n l κ s = (safeNearChiProduct n l κ).real {p | nearRatio n l p≤s} := by
  rcases h with ⟨hn,hl,hd,hκ,hκ'⟩
  have v : CrossoverValid n l κ := ⟨hn,hl,hd,hκ,hκ'⟩
  have H := normalized_gaussian_comparison_law hn hl hd ⟨hκ.le,hκ'⟩
  have he := congrArg (fun M : Measure ℝ => M (Iic s)) H
  have hm : Measurable (nearRatio n l) := by unfold nearRatio nearEmpirical; fun_prop
  rw [Measure.map_apply (nearQgauss_measurable n l (by omega)) measurableSet_Iic,
      Measure.map_apply hm measurableSet_Iic] at he
  simp only [comparisonCDF,safeNearCoupling,safeNearChiProduct,if_pos v,measureReal_def]
  exact congrArg ENNReal.toReal he

lemma safeNearChiProduct_ae_pos {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ)
    (hχ : ∀ᵐ x ∂chiSquaredLaw (n-l:ℕ), 0<x) :
    ∀ᵐ p ∂safeNearChiProduct n l κ, 0<p.2/((n-l:ℕ):ℝ) := by
  letI : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  letI : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  rw [safeNearChiProduct,if_pos h,nearChiProduct]
  have hs : ∀ᵐ p ∂(Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ)).prod (chiSquaredLaw (n-l:ℕ)), 0<p.2 := by
    exact (measurePreserving_snd (μ:=Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ))
      (ν:=chiSquaredLaw (n-l:ℕ))).quasiMeasurePreserving.ae hχ
  filter_upwards [hs] with p hp
  exact div_pos hp (crossoverCodim_pos h)

lemma safeNearChiProduct_survival {n l : ℕ} {κ z : ℝ} (h : CrossoverValid n l κ)
    : (safeNearChiProduct n l κ).real {p | z≤p.2/((n-l:ℕ):ℝ)} =
      (chiSquaredLaw (n-l:ℕ)).real {x | z≤x/((n-l:ℕ):ℝ)} := by
  letI : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  letI : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  let S : Set ℝ := {x | z≤x/((n-l:ℕ):ℝ)}
  have he : {p : (Fin l→ℝ)×ℝ | z≤p.2/((n-l:ℕ):ℝ)} = (univ : Set (Fin l→ℝ)) ×ˢ S := by
    ext ⟨p,x⟩; simp [S]
  simp only [safeNearChiProduct,if_pos h,he,nearChiProduct,measureReal_def,
    Measure.prod_prod,measure_univ,one_mul,S]

theorem comparisonCDF_limit_at_pos {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n))
    (hχpos : ∀ᶠ n in atTop, ∀ᵐ x ∂chiSquaredLaw (n-l n:ℕ), 0<x)
    {s : ℝ} (hs : 0<s) (G : ℝ→ℝ) (hG : ContinuousAt G (quarticM a/s))
    (hχ : ∃ ρ>0, ∀ z, dist z (quarticM a/s)<ρ →
      Tendsto (fun n => (chiSquaredLaw (n-l n:ℕ)).real {x | z≤x/((n-l n:ℕ):ℝ)}) atTop (𝓝 (G z))) :
    Tendsto (fun n => comparisonCDF n (l n) (ks n) s) atTop (𝓝 (G (quarticM a/s))) := by
  let P n := safeNearChiProduct n (l n) (ks n)
  let A (n : ℕ) (p : (Fin (l n)→ℝ)×ℝ) :=
    (((n-1:ℕ):ℝ)/(n:ℝ))*nearEmpirical n (l n) p.1
  let X (n : ℕ) (p : (Fin (l n)→ℝ)×ℝ) := p.2/((n-l n:ℕ):ℝ)
  have hp : ∀ᶠ n in atTop, ∀ᵐ w ∂P n, 0<X n w := by
    filter_upwards [hv,hχpos] with n hn hχn
    exact safeNearChiProduct_ae_pos hn hχn
  obtain ⟨ρ,hρ,hχ'⟩ := hχ
  have hχ'' : ∃ r>0, ∀ z, dist z (quarticM a/s)<r →
      Tendsto (fun n => (P n).real {p | z≤X n p}) atTop (𝓝 (G z)) := by
    refine ⟨ρ,hρ,fun z hz => (hχ' z hz).congr' ?_⟩
    filter_upwards [hv] with n hn
    exact (safeNearChiProduct_survival (z:=z) hn).symm
  have H := inverseChi_cdf_limit P A X (quarticM a) s hs hp
    (fun δ hδ => nearNumerator_prob_limit hk hl hv hδ) G hG hχ''
  refine H.congr' ?_
  filter_upwards [hv] with n hn
  exact (comparisonCDF_eq_ratio (s:=s) hn).symm

#print axioms comparisonCDF_limit_at_pos
end KiwiLean.S0006

````

## KiwiLean/S0006/CrossoverProbabilityExact.lean

SHA256: e0d73dd014e20ad648486cd625eb559466c904f94fb48926e9b3a02f6526cc09

````lean
import KiwiLean.S0006.CrossoverComparisonAssembly
import KiwiLean.S0006.CrossoverChiSurvival
import KiwiLean.S0006.CrossoverAssemblyBasics
import KiwiLean.S0006.Dec23SlopeCoordinates
import KiwiLean.S0006.CrossoverNearestBasic
import KiwiLean.S0006.DimensionEndpoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The three crossover regimes follow by the actual Gaussian comparison,
empirical quartic moments, and local survival/CDF limits. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

theorem section_limit_diverging_codim_below {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n))
    (hd : Tendsto (fun n => n-l n) atTop atTop)
    {t : ℝ} (ht : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 t))
    (htp : 0<t) (hMt : quarticM a<t) :
    Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal)
      atTop (𝓝 1) := by
  apply section_limit_of_local_comparison hv ht (fun _ => 1) continuousAt_const
  let ρ := min (t/2) ((t-quarticM a)/2)
  have hρ : 0<ρ := lt_min (div_pos htp (by norm_num)) (div_pos (sub_pos.mpr hMt) (by norm_num))
  refine ⟨ρ,hρ,fun s hs => ?_⟩
  have hdist : |s-t|<ρ := by simpa only [Real.dist_eq] using hs
  have hsp : 0<s := by
    have H : ρ≤t/2 := min_le_left _ _
    linarith only [(abs_lt.mp hdist).1,H,htp]
  have hMs : quarticM a<s := by
    have H : ρ≤(t-quarticM a)/2 := min_le_right _ _
    linarith only [(abs_lt.mp hdist).1,H,hMt]
  have hχ := chiSurvival_local_below hd ((div_lt_one₀ hsp).mpr hMs)
  exact comparisonCDF_limit_at_pos hk hl hv
    (.of_forall fun _ => chiSquared_ae_positive _) hsp (fun _ => 1) continuousAt_const hχ

theorem section_limit_diverging_codim_above {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n))
    (hd : Tendsto (fun n => n-l n) atTop atTop)
    {t : ℝ} (ht : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 t))
    (htp : 0<t) (hMt : t<quarticM a) :
    Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal)
      atTop (𝓝 0) := by
  apply section_limit_of_local_comparison hv ht (fun _ => 0) continuousAt_const
  let ρ := min (t/2) ((quarticM a-t)/2)
  have hρ : 0<ρ := lt_min (div_pos htp (by norm_num)) (div_pos (sub_pos.mpr hMt) (by norm_num))
  refine ⟨ρ,hρ,fun s hs => ?_⟩
  have hdist : |s-t|<ρ := by simpa only [Real.dist_eq] using hs
  have hsp : 0<s := by
    have H : ρ≤t/2 := min_le_left _ _
    linarith only [(abs_lt.mp hdist).1,H,htp]
  have hMs : s<quarticM a := by
    have H : ρ≤(quarticM a-t)/2 := min_le_right _ _
    linarith only [(abs_lt.mp hdist).2,H,hMt]
  have hdiv : 1<quarticM a/s := (lt_div_iff₀ hsp).mpr (by simpa using hMs)
  have hχ := chiSurvival_local_above hd hdiv
  exact comparisonCDF_limit_at_pos hk hl hv
    (.of_forall fun _ => chiSquared_ae_positive _) hsp (fun _ => 0) continuousAt_const hχ

theorem section_limit_fixed_codim {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n))
    {d : ℕ} (hd0 : 0<d) (hd : ∀ᶠ n in atTop, n-l n=d)
    {t : ℝ} (ht : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 t))
    (htp : 0<t) :
    Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal)
      atTop (𝓝 (chiSurvival d (quarticM a/t))) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
  let F : ℝ→ℝ := fun s => chiSurvival d (quarticM a/s)
  have hF : ContinuousAt F t :=
    (continuous_chiSurvival hdR).continuousAt.comp
      (continuousAt_const.div continuousAt_id htp.ne')
  apply section_limit_of_local_comparison hv ht F hF
  refine ⟨t/2,by linarith,fun s hs => ?_⟩
  have hdist : |s-t|<t/2 := by simpa [Real.dist_eq] using hs
  have hsp : 0<s := by linarith [(abs_lt.mp hdist).1]
  apply comparisonCDF_limit_at_pos hk hl hv (.of_forall fun _ => chiSquared_ae_positive _)
      hsp (chiSurvival d) (continuous_chiSurvival hdR).continuousAt
  refine ⟨1,by norm_num,fun z _ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hd] with n hn
  simp [chiSurvival,hn]

#print axioms section_limit_diverging_codim_below
#print axioms section_limit_diverging_codim_above
#print axioms section_limit_fixed_codim
end KiwiLean.S0006

/-! Literal versions of the three exact crossover probability statements
for actual uniformly sampled Euclidean bodies. Every asymptotic threshold
is strict; no assertion is made at the equality transition. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology

lemma quarticM_pos {κ : ℝ} (hκ : κ≤1) : 0<quarticM κ := by
  unfold quarticM
  exact Quartic.limit_moment_pos 1 hκ

theorem quarticM_zero : quarticM 0 = Real.sqrt 8 * Real.Gamma (3/4) / Real.Gamma (1/4) :=
  Quartic.quartic_second_zero

lemma eventually_crossover_valid {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hd : ∀ᶠ n in atTop, l n+3≤n) {ks : ℕ→ℝ}
    (hk : ∀ᶠ n in atTop, ks n∈Ioc 0 1) :
    ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n) := by
  filter_upwards [eventually_ge_atTop (16:ℕ),hl.eventually (eventually_ge_atTop (2:ℕ)),hd,hk]
    with n hn hln hdn hkn
  exact ⟨hn,hln,hdn,hkn.1,hkn.2⟩

lemma relative_sample_count_near_one {l : ℕ→ℕ} (hd : ∀ᶠ n in atTop, l n≤n)
    (hr : Tendsto (fun n => ((n-l n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (l n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  rw [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n h hn
  rw [Nat.cast_sub h]
  field_simp [show (n:ℝ)≠0 by positivity] <;> ring

lemma codim_tendsto_of_proportional {l : ℕ→ℕ} {γ : ℝ} (hγ : γ<1)
    (hl : Tendsto (fun n => (l n:ℝ)/(n:ℝ)) atTop (𝓝 γ))
    (hvalid : ∀ᶠ n in atTop, l n≤n) :
    Tendsto (fun n => n-l n) atTop atTop := by
  let c := (1-γ)/2
  have hc : 0<c := by dsimp [c]; linarith
  have hfrac : ∀ᶠ n in atTop, (l n:ℝ)/(n:ℝ)<1-c :=
    hl.eventually (eventually_lt_nhds (by dsimp [c]; linarith))
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [hfrac,hvalid,eventually_gt_atTop (0:ℕ),hnat.eventually (eventually_ge_atTop ((b:ℝ)/c))]
    with n hfr hln hn hbig
  have hn' : 0<(n:ℝ) := by positivity
  have h1 := (div_lt_iff₀ hn').mp hfr
  have h2 := (div_le_iff₀ hc).mp hbig
  have h3 : (b:ℝ)≤((n-l n:ℕ):ℝ) := by rw [Nat.cast_sub hln]; nlinarith
  exact_mod_cast h3

/-- Regime 1, genuine proportional dimension. -/
theorem crossover_probability_proportional {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hd : ∀ᶠ n in atTop, l n+3≤n) {γ : ℝ} (hγ : 0<γ) (hγ1 : γ<1)
    (hr : Tendsto (fun n => (l n:ℝ)/(n:ℝ)) atTop (𝓝 γ))
    {ks : ℕ→ℝ} {κ : ℝ} (hk : Tendsto ks atTop (𝓝 κ)) (hκ : 0<κ)
    (hks : ∀ᶠ n in atTop, ks n∈Ioc 0 1) :
    (γ<1/(1+2*κ*quarticM κ) →
      Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 1)) ∧
    (1/(1+2*κ*quarticM κ)<γ →
      Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 0)) := by
  have hv := eventually_crossover_valid hl hd hks
  have hκ1 : κ≤1 := (isClosed_Iic.mem_of_tendsto hk (hks.mono fun _ h => h.2))
  have hM := quarticM_pos hκ1
  have hdt := codim_tendsto_of_proportional hγ1 hr (hd.mono fun _ h => by omega)
  have ht := proportional_threshold_limit hr hk hγ hκ
  have ht' : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 ((1-γ)/(2*κ*γ))) := by
    refine ht.congr' ?_
    filter_upwards [hv] with n hn
    rcases hn with ⟨hnN,hnK,hkn,hpos,_⟩
    have hh := normalized_threshold_proportional (n:=(n:ℝ)) (k:=(l n:ℝ)) (κ:=ks n)
      (by exact_mod_cast (show n≠0 by omega)) (by exact_mod_cast (show l n≠0 by omega)) hpos.ne'
    unfold nearThreshold
    rw [Nat.cast_sub (by omega : l n≤n)]
    exact hh.symm
  have htp : 0<(1-γ)/(2*κ*γ) := div_pos (sub_pos.mpr hγ1) (by positivity)
  constructor
  · intro h
    exact section_limit_diverging_codim_below hk hl hv hdt ht' htp
      ((proportional_phase_below hγ hκ hM.le).mpr h)
  · intro h
    exact section_limit_diverging_codim_above hk hl hv hdt ht' htp
      ((proportional_phase_above hγ hκ hM.le).mpr h)

/-- Regime 2, sublinear but diverging codimension. -/
theorem crossover_probability_sublinear_codim {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hd : Tendsto (fun n => n-l n) atTop atTop)
    (hrd : Tendsto (fun n => ((n-l n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0))
    {lam : ℝ} (hLam : 0<lam) :
    let ks : ℕ→ℝ := fun n => lam*((n-l n:ℕ):ℝ)/(n:ℝ)
    (2*lam*quarticM 0<1 →
      Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 1)) ∧
    (1<2*lam*quarticM 0 →
      Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 0)) := by
  let ks : ℕ→ℝ := fun n => lam*((n-l n:ℕ):ℝ)/(n:ℝ)
  have hd' : ∀ᶠ n in atTop, l n+3≤n := (hd.eventually (eventually_ge_atTop (3:ℕ))).mono fun n h => by omega
  have hk : Tendsto ks atTop (𝓝 0) := by simpa [ks,mul_div_assoc] using hrd.const_mul lam
  have hks : ∀ᶠ n in atTop, ks n∈Ioc 0 1 := by
    filter_upwards [hd',eventually_gt_atTop (0:ℕ),hk.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
      with n hdn hn hkn
    have hdn' : 0<((n-l n:ℕ):ℝ) := by exact_mod_cast (show 0<n-l n by omega)
    exact ⟨by dsimp [ks]; positivity,hkn.le⟩
  have hv := eventually_crossover_valid hl hd' hks
  have hr := relative_sample_count_near_one (hd'.mono fun _ h => by omega) hrd
  have ht := near_full_threshold_limit hr hLam
  have ht' : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 (1/(2*lam))) := by
    refine ht.congr' ?_
    filter_upwards [hv] with n hn
    rcases hn with ⟨hnN,hnK,hkn,hpos,_⟩
    have H := normalized_threshold_small_codim (n:=(n:ℝ)) (k:=(l n:ℝ)) (lam:=lam)
      (by exact_mod_cast (show n≠0 by omega)) (by exact_mod_cast (show l n≠0 by omega)) hLam.ne'
      (sub_ne_zero.mpr (by exact_mod_cast (show n≠l n by omega)))
    unfold nearThreshold ks
    rw [Nat.cast_sub (by omega : l n≤n)]
    exact H.symm
  have htp : 0<1/(2*lam) := by positivity
  change _ ∧ _
  constructor
  · intro h
    exact section_limit_diverging_codim_below hk hl hv hd ht' htp ((near_full_phase_below hLam).mpr h)
  · intro h
    exact section_limit_diverging_codim_above hk hl hv hd ht' htp ((near_full_phase_above hLam).mpr h)

/-- Regime 3, fixed codimension at least three. -/
theorem crossover_probability_fixed_codim {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {d : ℕ} (hd : 3≤d) (hfix : ∀ᶠ n in atTop, n-l n=d)
    {lam : ℝ} (hLam : 0<lam) :
    Tendsto (fun n => (sectionConvProbability n (l n) (Quartic.alphaN n (lam/(n:ℝ)))).toReal)
      atTop (𝓝 ((chiSquaredLaw d).real {x | 2*lam*quarticM 0≤x})) := by
  let ks : ℕ→ℝ := fun n => lam/(n:ℝ)
  have hd' : ∀ᶠ n in atTop, l n+3≤n := hfix.mono fun n h => by omega
  have hk : Tendsto ks atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hks : ∀ᶠ n in atTop, ks n∈Ioc 0 1 := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hk.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
      with n hn hkn
    exact ⟨by dsimp [ks]; positivity,hkn.le⟩
  have hv := eventually_crossover_valid hl hd' hks
  have hrd : Tendsto (fun n => ((n-l n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (d:ℝ)).congr' ?_
    filter_upwards [hfix] with n hn
    simp [hn]
  have hr := relative_sample_count_near_one (hd'.mono fun _ h => by omega) hrd
  have ht := fixed_codim_threshold_limit (d:=(d:ℝ)) hr hLam
  have ht' : Tendsto (fun n => nearThreshold n (l n) (ks n)) atTop (𝓝 ((d:ℝ)/(2*lam))) := by
    refine ht.congr' ?_
    filter_upwards [hv,hfix] with n hn hdn
    rcases hn with ⟨hnN,hnK,hkn,hpos,_⟩
    unfold nearThreshold ks
    rw [hdn]
    exact (normalized_threshold_fixed_codim (n:=(n:ℝ)) (k:=(l n:ℝ)) (d:=(d:ℝ)) (lam:=lam)
      (by exact_mod_cast (show n≠0 by omega)) (by exact_mod_cast (show l n≠0 by omega)) hLam.ne').symm
  have hd0 : 0<d := by omega
  have H := section_limit_fixed_codim hk hl hv hd0 hfix ht' (by positivity)
  have he : chiSurvival d (quarticM 0/((d:ℝ)/(2*lam))) =
      (chiSquaredLaw d).real {x | 2*lam*quarticM 0≤x} := by
    unfold chiSurvival
    congr 1
    ext x
    exact fixed_codim_chi_threshold hLam (by positivity)
  rwa [he] at H

#print axioms crossover_probability_proportional
#print axioms crossover_probability_sublinear_codim
#print axioms crossover_probability_fixed_codim
#print axioms quarticM_zero
end KiwiLean.S0006

/-! ### Prescribed standard Euclidean coordinates
The proof uses axis plus transverse coordinates, but the following transport
is equality of the *whole actual volume probability* with the literal iid
first-coordinate experiment in ℝⁿ, not a comparison of model statistics. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Set WithLp Filter
open scoped ENNReal Topology InnerProductSpace
set_option linter.unusedSectionVars false

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- The actual convexity event of the section spanned by the sampled points. -/
def crossSpanConvEvent (K : Set E) (l : ℕ) : Set (Fin l→E) :=
  {p | Convex ℝ (K ∩ (Submodule.span ℝ (range p) : Set E))}

/-- iid draws from normalized restricted Euclidean Lebesgue volume. -/
noncomputable def crossSpanConvProbability (K : Set E) (l : ℕ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin l => uniformIn K)) (crossSpanConvEvent K l)

private lemma crossUniform_finite (K : Set E) : IsFiniteMeasure (uniformIn K) := by
  constructor
  simp only [uniformIn, Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

private lemma crossUniform_isometry (J : E ≃ₗᵢ[ℝ] E') (K : Set E) (hK : MeasurableSet K) :
    MeasurePreserving J (uniformIn K) (uniformIn (J '' K)) := by
  have hp := J.measurePreserving
  have hImg : MeasurableSet (J '' K) := J.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hK
  have hr := Measure.restrict_map (μ:=(volume : Measure E)) hp.measurable hImg
  rw [preimage_image_eq _ J.injective,hp.map_eq] at hr
  have hv := hp.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (J '' K)
  rw [preimage_image_eq _ J.injective] at hv
  refine ⟨hp.measurable,?_⟩
  rw [uniformIn,Measure.map_smul _ hp.measurable.aemeasurable,←hr,hv]
  rfl

private lemma crossSpanEvent_isometry (J : E ≃ₗᵢ[ℝ] E') (K : Set E) (l : ℕ) :
    (fun p : Fin l→E => fun i => J (p i)) ⁻¹' crossSpanConvEvent (J '' K) l = crossSpanConvEvent K l := by
  ext p
  change Convex ℝ ((J '' K) ∩ (Submodule.span ℝ (range (fun i => J (p i))) : Set E')) ↔
    Convex ℝ (K ∩ (Submodule.span ℝ (range p) : Set E))
  have hs : J '' (Submodule.span ℝ (range p) : Set E) =
      (Submodule.span ℝ (range (fun i => J (p i))) : Set E') := by
    rw [Set.range_comp' J p]
    exact congrArg SetLike.coe (Submodule.map_span J.toLinearEquiv.toLinearMap (range p))
  rw [←hs,←image_inter J.injective]
  constructor
  · intro h
    have H := h.linear_preimage J.toLinearEquiv.toLinearMap
    change Convex ℝ (J ⁻¹' (J '' (K ∩ (Submodule.span ℝ (range p) : Set E)))) at H
    rwa [preimage_image_eq _ J.injective] at H
  · exact fun h => h.linear_image J.toLinearEquiv.toLinearMap

/-- Actual iid product probability and all sampled spans are invariant together. -/
lemma crossSpanConvProbability_isometry (J : E ≃ₗᵢ[ℝ] E') (K : Set E) (hK : MeasurableSet K) (l : ℕ) :
    crossSpanConvProbability K l = crossSpanConvProbability (J '' K) l := by
  let ν := uniformIn (J '' K)
  let _ : IsFiniteMeasure ν := crossUniform_finite _
  let L := MeasurableEquiv.piCongrRight (fun _ : Fin l => J.toMeasurableEquiv)
  have hp := measurePreserving_pi (fun _ : Fin l => uniformIn K) (fun _ : Fin l => ν)
    (fun _ => crossUniform_isometry J K hK)
  have he := hp.measure_preimage_emb L.measurableEmbedding (crossSpanConvEvent (J '' K) l)
  change (Measure.pi (fun _ : Fin l => uniformIn K))
      ((fun p : Fin l→E => fun i => J (p i)) ⁻¹' crossSpanConvEvent (J '' K) l) = _ at he
  rwa [crossSpanEvent_isometry] at he

/-- The probability defining all three regime limits is exactly the same in
literal EuclideanSpace ℝ (Fin n) with *any prescribed* unit axis. -/
theorem sectionConvProbability_eq_standard_axis {n : ℕ} (hn : 1≤n) (l : ℕ) (α : ℝ)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖=1) :
    sectionConvProbability n l α = crossSpanConvProbability (crossAxisBody e α) l := by
  let v := axis (TransverseSpace n)
  let K := crossAxisBody v α
  have hv : ‖v‖=1 := axis_unit
  let J₀ : AmbientSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (AmbientSpace n)).reindex (finCongr (dimension_ambient n hn))).repr
  let J := J₀.trans (ℝ ∙ (J₀ v-e))ᗮ.reflection
  have hJ : J v=e := Submodule.reflection_sub ((J₀.norm_map v).trans (hv.trans he.symm))
  have hImg : J '' K = crossAxisBody e α := by
    change J '' crossAxisBody v α = _
    rw [crossAxisBody_image,hJ]
  have hK : MeasurableSet K := by
    unfold K crossAxisBody paramGauge
    exact measurableSet_le (by fun_prop) measurable_const
  change crossSpanConvProbability K l = _
  rw [←hImg]
  exact crossSpanConvProbability_isometry J K hK l

/-- Literal standard-coordinate version with xᵢ appearing in the defining
inequality; in paper notation i=0 is the first coordinate x₁. -/
theorem sectionConvProbability_eq_coordinate (n l : ℕ) (α : ℝ) (i : Fin n) :
    sectionConvProbability n l α = crossSpanConvProbability
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖-α*(x i)^2/‖x‖≤1} l := by
  have he := (EuclideanSpace.orthonormal_single (ι:=Fin n) (𝕜:=ℝ)).norm_eq_one i
  have hn : 1≤n := by have hi := i.isLt; omega
  simpa [crossAxisBody,paramGauge,EuclideanSpace.inner_single_left] using
    sectionConvProbability_eq_standard_axis hn l α (EuclideanSpace.single i (1:ℝ)) he

noncomputable def crossoverFirstCoordinateProbability (n l : ℕ) (α : ℝ) : ℝ≥0∞ :=
  if hn : 0<n then crossSpanConvProbability
    {x : EuclideanSpace ℝ (Fin n) | ‖x‖-α*(x ⟨0,hn⟩)^2/‖x‖≤1} l else 0

lemma crossover_first_coordinate_limit_iff (l : ℕ→ℕ) (a : ℕ→ℝ) (P : ℝ) :
    Tendsto (fun n => (sectionConvProbability n (l n) (a n)).toReal) atTop (𝓝 P) ↔
    Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (a n)).toReal) atTop (𝓝 P) := by
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [crossoverFirstCoordinateProbability,dif_pos hn,sectionConvProbability_eq_coordinate n (l n) (a n) ⟨0,hn⟩]

#print axioms sectionConvProbability_eq_standard_axis
#print axioms sectionConvProbability_eq_coordinate
end KiwiLean.S0006

namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology

theorem crossover_probability_proportional_first_coordinate {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hd : ∀ᶠ n in atTop, l n+3≤n) {γ : ℝ} (hγ : 0<γ) (hγ1 : γ<1)
    (hr : Tendsto (fun n => (l n:ℝ)/(n:ℝ)) atTop (𝓝 γ))
    {ks : ℕ→ℝ} {κ : ℝ} (hk : Tendsto ks atTop (𝓝 κ)) (hκ : 0<κ)
    (hks : ∀ᶠ n in atTop, ks n∈Ioc 0 1) :
    (γ<1/(1+2*κ*quarticM κ) →
      Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 1)) ∧
    (1/(1+2*κ*quarticM κ)<γ →
      Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 0)) := by
  obtain ⟨hlo,hhi⟩ := crossover_probability_proportional hl hd hγ hγ1 hr hk hκ hks
  exact ⟨fun h => (crossover_first_coordinate_limit_iff l _ 1).mp (hlo h),
    fun h => (crossover_first_coordinate_limit_iff l _ 0).mp (hhi h)⟩

theorem crossover_probability_sublinear_codim_first_coordinate {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hd : Tendsto (fun n => n-l n) atTop atTop)
    (hrd : Tendsto (fun n => ((n-l n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0))
    {lam : ℝ} (hLam : 0<lam) :
    let ks : ℕ→ℝ := fun n => lam*((n-l n:ℕ):ℝ)/(n:ℝ)
    (2*lam*quarticM 0<1 →
      Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 1)) ∧
    (1<2*lam*quarticM 0 →
      Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (Quartic.alphaN n (ks n))).toReal) atTop (𝓝 0)) := by
  obtain ⟨hlo,hhi⟩ := crossover_probability_sublinear_codim hl hd hrd hLam
  exact ⟨fun h => (crossover_first_coordinate_limit_iff l _ 1).mp (hlo h),
    fun h => (crossover_first_coordinate_limit_iff l _ 0).mp (hhi h)⟩

theorem crossover_probability_fixed_codim_first_coordinate {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    {d : ℕ} (hd : 3≤d) (hfix : ∀ᶠ n in atTop, n-l n=d)
    {lam : ℝ} (hLam : 0<lam) :
    Tendsto (fun n => (crossoverFirstCoordinateProbability n (l n) (Quartic.alphaN n (lam/(n:ℝ)))).toReal)
      atTop (𝓝 ((chiSquaredLaw d).real {x | 2*lam*quarticM 0≤x})) := by
  exact (crossover_first_coordinate_limit_iff l _ _).mp
    (crossover_probability_fixed_codim hl hd hfix hLam)

#print axioms crossover_probability_proportional_first_coordinate
#print axioms crossover_probability_sublinear_codim_first_coordinate
#print axioms crossover_probability_fixed_codim_first_coordinate
end KiwiLean.S0006

````

## KiwiLean/S0006/ScopeAudit.lean

SHA256: 6c99a908fcad19059fa22e2c42ba51b5d1220e6f73ac84f31dd02b79a23b1c8b

````lean
import KiwiLean.S0006.StandardEuclidean
import KiwiLean.S0006.FixedComplete
import KiwiLean.S0006.SaturatedComplete
import KiwiLean.S0006.CrossoverDistanceExact
import KiwiLean.S0006.CrossoverProbabilityExact

/-! The declaration-level audit of the exact four manuscript endpoints. -/
#print axioms KiwiLean.S0006.standard_euclidean_counterexample
#print axioms KiwiLean.S0006.fixed_euclidean_counterexample
#print axioms KiwiLean.S0006.proportional_euclidean_counterexample
#print axioms KiwiLean.S0006.crossover_relative_distance_exact
#print axioms KiwiLean.S0006.crossover_distance_vanishing_codimension
#print axioms KiwiLean.S0006.crossover_distance_fixed_codimension
#print axioms KiwiLean.S0006.crossover_probability_proportional_first_coordinate
#print axioms KiwiLean.S0006.crossover_probability_sublinear_codim_first_coordinate
#print axioms KiwiLean.S0006.crossover_probability_fixed_codim_first_coordinate
#print axioms KiwiLean.S0006.quarticM_zero

````
