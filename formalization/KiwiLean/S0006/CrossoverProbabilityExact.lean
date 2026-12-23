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
  field_simp [show (n:ℝ)≠0 by positivity]; ring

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
  rw [crossoverFirstCoordinateProbability,dite_eq_left hn,sectionConvProbability_eq_coordinate n (l n) (a n) ⟨0,hn⟩]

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
