# Unverified crossover final comparison and asymptotic drafts

These Lean drafts are **not verified** and not imported by the library. They preserve work to resume after a reset. Promote to `.lean` only after compiling strictly with the pinned toolchain and checking endpoint axioms.

## CrossoverComparison.lean

```lean
import KiwiLean.S0006.CrossoverProbability
import KiwiLean.S0006.Dec23SlopeInputs
import KiwiLean.S0006.GramPerturbationEndpoint
import KiwiLean.S0006.GramErrorScale
import KiwiLean.S0006.CrossoverNormalizedChi
import KiwiLean.S0006.CrossoverCDF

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
  have hd' : 0<n-l := by omega
  positivity
lemma nearAlpha_lt_one {n : ℕ} (hn : 16≤n) {κ : ℝ} (hκ : κ≤1) :
    Quartic.alphaN n κ<1 := by
  have hn' : 16≤(n:ℝ) := by exact_mod_cast hn
  have hs : 4≤Real.sqrt (n:ℝ) := by
    have H := Real.sqrt_le_sqrt hn'
    norm_num at H
    exact H
  unfold Quartic.alphaN
  have h := (div_lt_iff₀ (show 0<Real.sqrt (n:ℝ) by positivity)).mpr
    (show κ<(1/2:ℝ)*Real.sqrt n by linarith)
  linarith
lemma nearAlpha_gt_half {n : ℕ} (hn : 16≤n) {κ : ℝ} (hκ : 0<κ) :
    1/2<Quartic.alphaN n κ := by
  unfold Quartic.alphaN
  linarith [div_pos hκ (show 0<Real.sqrt (n:ℝ) by positivity)]

theorem nearCoupling_prob {n l : ℕ} (hn : 16≤n) {κ : ℝ} (hk : κ∈Icc 0 1) :
    IsProbabilityMeasure (nearCoupling n l κ) := by
  have hn' : 0<n-1 := by omega
  let _ : Nonempty (Fin (n-1)) := ⟨⟨0,hn'⟩⟩
  let _ := Quartic.oneSlope_probability hn hk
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
    have hs : 0<Real.sqrt (n:ℝ) := by positivity
    have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hd' : 0<((n-l:ℕ):ℝ) := by exact_mod_cast (show 0<n-l by omega)
    have hα : 0<2*Quartic.alphaN n κ-1 := by linarith [nearAlpha_gt_half hn hκ]
    unfold nearThreshold nearScale Quartic.alphaN
    field_simp [hκ.ne',hs.ne',hl'.ne',hd'.ne']
    ring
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
  let P := nearCoupling n l κ
  let _ := Quartic.oneSlope_probability hn hk
  have hh := gramCoupling_L1_error_nat (I:=I) l (by omega) (by simp [I]; omega)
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
    have hs : 0<Real.sqrt (n:ℝ) := by positivity
    change V≤C/Real.sqrt (n:ℝ) at H
    exact (by rw [mul_comm]; exact (le_div_iff₀ hs).mp H)
  have hm : 2<((n-1:ℕ):ℝ) := by exact_mod_cast (show 2<n-1 by omega)
  have hmn : ((n-1:ℕ):ℝ)≤n := by exact_mod_cast (show n-1≤n by omega)
  have hl' : 0<(l:ℝ) := by positivity
  have hd' : 3≤((n-l:ℕ):ℝ) := by exact_mod_cast (show 3≤n-l by omega)
  have he := hh.2
  dsimp only [I] at he
  rw [Fintype.card_fin,show n-1+1-l=n-l by omega] at he
  exact normalized_gram_error_bound (show 0<(n:ℝ) by positivity) hm hmn hl' hd' hV0 hV he

#print axioms sectionConvProbability_normalized
#print axioms near_normalized_L1
end KiwiLean.S0006

```

## CrossoverComparisonLaw.lean

```lean
import KiwiLean.S0006.CrossoverComparison
import KiwiLean.S0006.CrossoverChiLimit
import KiwiLean.S0006.Dec23EmpiricalLimit

/-! The exact normalized comparison distribution has the empirical
squared-slope statistic and an independent chi-square radius. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

noncomputable def nearEmpirical (n l : ℕ) (h : Fin l→ℝ) : ℝ :=
  Real.sqrt (n:ℝ)*‖toLp 2 h‖^2/l

noncomputable def nearChiProduct (n l : ℕ) (κ : ℝ) : Measure ((Fin l→ℝ)×ℝ) :=
  (Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ)).prod (chiSquaredLaw (n-l))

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
  let _ := Quartic.oneSlope_probability hn hk
  let P := nearCoupling n l κ
  let rawQ : NearSample n l→ℝ := fun p => inverseGramQ (coupledGauss p) (slopeCoordinates p)
  let scaleQ : ℝ→ℝ := fun q => ((n-1:ℕ):ℝ)*q/nearScale n l
  have hmraw : Measurable rawQ := measurable_inverseGramQ_joint.comp
    (measurable_swap.comp (gramCoupling_gaussian_slope (I:=I) (J:=J) μ).measurable)
  have hmscale : Measurable scaleQ := by dsimp [scaleQ]; fun_prop
  have he : nearQgauss n l = scaleQ ∘ rawQ := by
    funext p
    simp [nearQgauss, coupledGaussianQ,scaleQ,rawQ]
  have h := gramCoupling_inverseChi_law_nat (I:=I) l (by omega) (by simp [I]; omega) μ
  dsimp only [I] at h
  have hcard : Fintype.card (Fin (n-1))+1-l=n-l := by simp; omega
  rw [hcard] at h
  change P.map rawQ = (nearChiProduct n l κ).map
    (fun p => ‖toLp 2 p.1‖^2*p.2⁻¹) at h
  rw [he,← Measure.map_map hmscale hmraw,h,
    Measure.map_map hmscale (by fun_prop)]
  congr 1
  funext p
  exact normalized_inverseChi_value (by positivity : 0<(n:ℝ))
    (by positivity : 0<(l:ℝ)) (by exact_mod_cast (show 0<n-l by omega))

theorem nearEmpirical_eq_avgSq (n l : ℕ) (w : Fin l→Quartic.XSpace n) :
    nearEmpirical n l (fun i => (w i).1/‖(w i).2‖) = Quartic.avgSq n l w := by
  rw [Quartic.avgSq_eq_slopeEnergy]
  unfold nearEmpirical
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,ofLp_toLp]
  rw [div_div_eq_mul_div,mul_comm]

#print axioms normalized_gaussian_comparison_law
#print axioms nearEmpirical_eq_avgSq
end KiwiLean.S0006

```

## CrossoverChiLimit.lean

```lean
import KiwiLean.S0006.CrossoverRealBounds
import KiwiLean.S0006.CrossoverNormalizedChi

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

```

## CrossoverMovingCDF.lean

```lean
import KiwiLean.S0006.CrossoverRandomThreshold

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

```

## CrossoverRegimes.lean

```lean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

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
  simpa using H

theorem fixed_codim_threshold_limit {r : ℕ→ℝ} (hr : Tendsto r atTop (𝓝 1))
    {lam d : ℝ} (h : 0<lam) :
    Tendsto (fun n => d/(2*lam*r n)) atTop (𝓝 (d/(2*lam))) := by
  have H := (tendsto_const_nhds (x:=d)).div (hr.const_mul (2*lam)) (by positivity)
  simpa using H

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

theorem fixed_codim_chi_threshold {lam M d X : ℝ} (hlam : 0<lam) (hd : 0<d) :
    M/(d/(2*lam))≤X/d ↔ 2*lam*M≤X := by
  rw [div_div_eq_mul_div,div_le_div_iff_of_pos_right hd,mul_comm]

#print axioms proportional_threshold_limit
#print axioms fixed_codim_chi_threshold
end KiwiLean.S0006

```
