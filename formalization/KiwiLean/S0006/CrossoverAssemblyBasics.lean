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
    exact hu.trans (add_le_add hmono' (le_refl _))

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
      rw [mem_ofPred_eq,mem_ofPred_eq,←sub_div,abs_div,abs_of_pos hs,le_div_iff₀ hs]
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
  have hsmall : |c n-1| * |a|<ε/2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0<2*(|a|+1))).mp hn2'
    nlinarith [abs_nonneg (c n-1)]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  change ε≤|c n*A n w-a| at hw
  change ε/4≤|A n w-a|
  have heq : c n*A n w-a=c n*(A n w-a)+(c n-1)*a := by ring
  have hsum : |c n*A n w-a|≤ |c n| * |A n w-a|+|c n-1| * |a| := by
    rw [heq]; simpa only [abs_mul] using abs_add_le (c n*(A n w-a)) ((c n-1)*a)
  have hprod := mul_le_mul_of_nonneg_right hcn (abs_nonneg (A n w-a))
  linarith

#print axioms inverseChi_cdf_limit
#print axioms scale_probability_limit
end KiwiLean.S0006
