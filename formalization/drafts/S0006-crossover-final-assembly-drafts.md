# Unverified final crossover assembly — consolidated checkpoint

These Lean drafts are **not verified** and not imported by the ranked proof library. The basic intermediate modules are consolidated to avoid repeated imports; downstream proof wrappers are still drafts. Promote only after strict source checks and final axiom audits.

## CrossoverAssemblyBasics.lean

```lean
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

```

## CrossoverProbability.lean

```lean
import KiwiLean.S0006.CrossoverAssemblyBasics
import KiwiLean.S0006.PhysicalPolar
import KiwiLean.S0006.GramCoupling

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

```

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

## CrossoverEmpiricalTransfer.lean

```lean
import KiwiLean.S0006.CrossoverComparisonLaw
import KiwiLean.S0006.CrossoverChiLimit
import KiwiLean.S0006.Dec23SlopeCoordinates

/-! Transfer the actual iid physical-slope LLN to the exact product space
of slopes and chi radii. Invalid small parameters are replaced by zero
measure only to simplify statements about eventually-valid sequences. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Filter Real
open scoped ENNReal Topology

def CrossoverValid (n l : ℕ) (κ : ℝ) : Prop :=
  16≤n ∧ 2≤l ∧ l+3≤n ∧ 0<κ ∧ κ≤1

noncomputable def safeNearChiProduct (n l : ℕ) (κ : ℝ) : Measure ((Fin l→ℝ)×ℝ) :=
  if CrossoverValid n l κ then nearChiProduct n l κ else 0

lemma nearChiProduct_probability {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ) :
    IsProbabilityMeasure (nearChiProduct n l κ) := by
  rcases h with ⟨hn,hl,hd,hκ,hκ'⟩
  let _ := Quartic.oneSlope_probability hn ⟨hκ.le,hκ'⟩
  let _ : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) :=
    isProbabilityMeasure_gammaMeasure
      (by change 0<((n-l:ℕ):ℝ)/2; exact div_pos (by positivity) (by norm_num))
      (by norm_num)
  unfold nearChiProduct
  infer_instance

instance safeNearChiProduct_finite (n l : ℕ) (κ : ℝ) :
    IsFiniteMeasure (safeNearChiProduct n l κ) := by
  unfold safeNearChiProduct
  split_ifs with h
  · let _ := nearChiProduct_probability h
    infer_instance
  · infer_instance

lemma nearEmpirical_eq_energy (n l : ℕ) (h : Fin l→ℝ) :
    nearEmpirical n l h = (∑ i, h i^2)/((l:ℝ)/Real.sqrt n) := by
  unfold nearEmpirical
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,ofLp_toLp]
  rw [div_div_eq_mul_div,mul_comm]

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
  let _ := nearChiProduct_probability hn
  let _ := Quartic.oneSlope_probability hn.1 ⟨hn.2.2.2.1.le,hn.2.2.2.2⟩
  let _ : IsProbabilityMeasure (chiSquaredLaw (n-l n:ℕ)) :=
    isProbabilityMeasure_gammaMeasure
      (by change 0<((n-l n:ℕ):ℝ)/2; exact div_pos (by positivity) (by norm_num))
      (by norm_num)
  let A : Set (Fin (l n)→ℝ) :=
    {h | ε≤|(∑ i, h i^2)/((l n:ℝ)/Real.sqrt n)-quarticM a|}
  have he : {p : (Fin (l n)→ℝ)×ℝ | ε≤|nearEmpirical n (l n) p.1-quarticM a|} =
      A ×ˢ (univ : Set ℝ) := by
    ext ⟨p,x⟩
    simp [A,nearEmpirical_eq_energy]
  change ((Measure.pi (fun _ : Fin (l n) => Quartic.oneSlope n (ks n))) A).toReal = _
  rw [safeNearChiProduct,if_pos hn,he,nearChiProduct,measureReal_def,Measure.prod_prod,measure_univ,mul_one]

theorem nearNumerator_prob_limit {ks : ℕ→ℝ} {a : ℝ} (hk : Tendsto ks atTop (𝓝 a))
    {l : ℕ→ℕ} (hl : Tendsto l atTop atTop)
    (hv : ∀ᶠ n in atTop, CrossoverValid n (l n) (ks n)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => (safeNearChiProduct n (l n) (ks n)).real
      {p | ε≤|(((n-1:ℕ):ℝ)/(n:ℝ))*nearEmpirical n (l n) p.1-quarticM a|})
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hr := tendsto_const_nhds.sub hi (x:=1)
  have hc : Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    rw [sub_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have hn' : 0<(n:ℝ) := by positivity
    field_simp [hn'.ne']
  exact scale_probability_limit (fun n => safeNearChiProduct n (l n) (ks n))
    (fun n p => nearEmpirical n (l n) p.1) (quarticM a)
    (fun n => ((n-1:ℕ):ℝ)/(n:ℝ)) hc
    (fun δ hδ => nearEmpirical_slope_prob_limit hk hl hv hδ) ε hε

#print axioms nearNumerator_prob_limit
end KiwiLean.S0006

```

## CrossoverSectionLimit.lean

```lean
import KiwiLean.S0006.CrossoverComparisonLaw
import KiwiLean.S0006.CrossoverEmpiricalTransfer
import KiwiLean.S0006.CrossoverMovingCDF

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
  · let _ := nearCoupling_prob h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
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
  exact measureReal_mono (fun p hp=>hp.trans hab) (measure_ne_top _ _)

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
    let _ := nearCoupling_prob hn ⟨hκ.le,hκ'⟩
    have hQ := sectionConvProbability_normalized hn hl hd hκ hκ'
    have hI := (near_normalized_L1 hn hl hd ⟨hκ.le,hκ'⟩).1
    have hL := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => abs_nonneg _)
    have hB := sublevel_perturbation_reverse_real P (nearQ n (l n)) (nearQgauss n (l n))
      (nearQ_measurable n (l n) (by omega)) (nearQgauss_measurable n (l n) (by omega))
      (tN n) δ hδ (by rw [← hL]; exact ENNReal.ofReal_ne_top)
    rw [← hL,ENNReal.toReal_ofReal (integral_nonneg (fun _=>abs_nonneg _))] at hB
    change P.real {w | nearQgauss n (l n) w≤tN n-δ} ≤
      P.real {w | nearQ n (l n) w≤tN n}+ (∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P)/δ at hB
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,if_pos v,hQ,measureReal_def] using hB
  · intro δ hδ
    filter_upwards [hv] with n hn
    rcases hn with ⟨hn,hl,hd,hκ,hκ'⟩
    have v : CrossoverValid n (l n) (ks n) := ⟨hn,hl,hd,hκ,hκ'⟩
    let P := nearCoupling n (l n) (ks n)
    let _ := nearCoupling_prob hn ⟨hκ.le,hκ'⟩
    have hQ := sectionConvProbability_normalized hn hl hd hκ hκ'
    have hI := (near_normalized_L1 hn hl hd ⟨hκ.le,hκ'⟩).1
    have hL := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => abs_nonneg _)
    have hB := sublevel_perturbation_bound_real P (nearQ n (l n)) (nearQgauss n (l n))
      (nearQ_measurable n (l n) (by omega)) (nearQgauss_measurable n (l n) (by omega))
      (tN n) δ hδ (by rw [← hL]; exact ENNReal.ofReal_ne_top)
    rw [← hL,ENNReal.toReal_ofReal (integral_nonneg (fun _=>abs_nonneg _))] at hB
    change P.real {w | nearQ n (l n) w≤tN n} ≤
      P.real {w | nearQgauss n (l n) w≤tN n+δ}+ (∫ w, |nearQ n (l n) w-nearQgauss n (l n) w| ∂P)/δ at hB
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,if_pos v,hQ,measureReal_def] using hB

#print axioms comparisonError_tendsto
#print axioms section_limit_of_local_comparison
end KiwiLean.S0006

```

## CrossoverRatioLimit.lean

```lean
import KiwiLean.S0006.CrossoverSectionLimit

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
  rw [Measure.map_apply (nearQgauss_measurable n l (by omega)) measurableSet_Iic,
      Measure.map_apply (by unfold nearRatio nearEmpirical; fun_prop) measurableSet_Iic] at he
  simp only [comparisonCDF,safeNearCoupling,safeNearChiProduct,if_pos v,measureReal_def]
  exact congrArg ENNReal.toReal he

lemma safeNearChiProduct_ae_pos {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ)
    (hχ : ∀ᵐ x ∂chiSquaredLaw (n-l:ℕ), 0<x) :
    ∀ᵐ p ∂safeNearChiProduct n l κ, 0<p.2/((n-l:ℕ):ℝ) := by
  let _ := Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  rw [safeNearChiProduct,if_pos h,nearChiProduct]
  have hs : ∀ᵐ p ∂(Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ)).prod (chiSquaredLaw (n-l:ℕ)), 0<p.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [(measurePreserving_snd (μ:=Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ))
      (ν:=chiSquaredLaw (n-l:ℕ))).map_eq]
    exact hχ
  filter_upwards [hs] with p hp
  exact div_pos hp (by have : 0<n-l := by have := h.2.2.1; omega; positivity)

lemma safeNearChiProduct_survival {n l : ℕ} {κ z : ℝ} (h : CrossoverValid n l κ)
    : (safeNearChiProduct n l κ).real {p | z≤p.2/((n-l:ℕ):ℝ)} =
      (chiSquaredLaw (n-l:ℕ)).real {x | z≤x/((n-l:ℕ):ℝ)} := by
  let _ := Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  let S : Set ℝ := {x | z≤x/((n-l:ℕ):ℝ)}
  have he : {p : (Fin l→ℝ)×ℝ | z≤p.2/((n-l:ℕ):ℝ)} = (univ : Set (Fin l→ℝ)) ×ˢ S := by
    ext ⟨p,x⟩; simp [S]
  rw [safeNearChiProduct,if_pos h,he,nearChiProduct,measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  rfl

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

```

## CrossoverRegimeLimits.lean

```lean
import KiwiLean.S0006.CrossoverRatioLimit
import KiwiLean.S0006.CrossoverChiSurvival
import KiwiLean.S0006.CrossoverAssemblyBasics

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

```

## CrossoverFinalProbability.lean

```lean
import KiwiLean.S0006.CrossoverRegimeLimits
import KiwiLean.S0006.Dec23QuarticGamma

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
  field_simp [show (n:ℝ)≠0 by positivity]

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
  have htp : 0<(1-γ)/(2*κ*γ) := by positivity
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

```
