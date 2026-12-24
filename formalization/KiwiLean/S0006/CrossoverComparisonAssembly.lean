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
  let _ : Nonempty I := ⟨⟨0,Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1<2) hn)⟩⟩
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
    exact (measurePreserving_fst (μ:=W) (ν:=H)).quasiMeasurePreserving.ae hW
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
         exact (K.measure_preimage hr.nullMeasurableSet).symm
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
  let : IsProbabilityMeasure (Quartic.oneSlope n κ) := Quartic.oneSlope_probability hn hk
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
    have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hd' : 0<((n-l:ℕ):ℝ) := by exact_mod_cast (show 0<n-l by omega)
    have hα : 2*Quartic.alphaN n κ-1=2*κ/Real.sqrt n := by
      unfold Quartic.alphaN
      ring
    rw [hα,one_div_div,nearThreshold,nearScale,
      div_mul_div_cancel₀' hd'.ne' (2*κ*l) ((l:ℝ)*Real.sqrt n),
      mul_comm (l:ℝ) (Real.sqrt n),mul_div_mul_right _ _ hl'.ne']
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
  let _ : Nonempty I := ⟨⟨0,by omega⟩⟩
  let μ := Quartic.oneSlope n κ
  let : IsProbabilityMeasure μ := Quartic.oneSlope_probability hn hk
  have hh := gramCoupling_L1_error_nat (I:=I) l (by omega)
      (by simpa only [I,Fintype.card_fin] using (show l+2≤n-1 by omega))
      μ (Quartic.integrable_slope_sq hn hk) (Quartic.slope_integral_zero n κ)
  have hb : 0<nearScale n l := nearScale_pos (by omega) (by omega) (by omega)
  have hfun : (fun p : NearSample n l => |nearQ n l p-nearQgauss n l p|) =
      fun p => |coupledOriginalQ p-coupledGaussianQ p| / nearScale n l := by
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
  let _ : Nonempty I := ⟨⟨0,by omega⟩⟩
  let μ := Quartic.oneSlope n κ
  let : IsProbabilityMeasure μ := Quartic.oneSlope_probability hn hk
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
  let : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  let : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  unfold nearChiProduct
  infer_instance

instance safeNearChiProduct_finite (n l : ℕ) (κ : ℝ) :
    IsFiniteMeasure (safeNearChiProduct n l κ) := by
  unfold safeNearChiProduct
  split_ifs with h
  · let : IsProbabilityMeasure (nearChiProduct n l κ) := nearChiProduct_probability h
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
  let : IsProbabilityMeasure (chiSquaredLaw (n-l n:ℕ)) := crossoverChi_probability hn
  let A : Set (Fin (l n)→ℝ) :=
    {h | ε≤|(∑ i, h i^2)/((l n:ℝ)/Real.sqrt n)-quarticM a|}
  have he : {p : (Fin (l n)→ℝ)×ℝ | ε≤|nearEmpirical n (l n) p.1-quarticM a|} =
      A ×ˢ (univ : Set ℝ) := by
    ext ⟨p,x⟩
    simp [A,nearEmpirical_eq_energy]
  change ((Measure.pi (fun _ : Fin (l n) => Quartic.oneSlope n (ks n))) A).toReal = _
  simp only [safeNearChiProduct,ite_eq_left hn,he,nearChiProduct,measureReal_def,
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
    rw [sub_div,div_self hn'.ne']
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
  · let : IsProbabilityMeasure (nearCoupling n l κ) :=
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
  simp only [comparisonError,safeNearCoupling,ite_eq_left hn,C]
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
    let : IsProbabilityMeasure P := nearCoupling_prob (l:=l n) hn ⟨hκ.le,hκ'⟩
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
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,ite_eq_left v,hQ,measureReal_def] using hB
  · intro δ hδ
    filter_upwards [hv] with n hn
    rcases hn with ⟨hn,hl,hd,hκ,hκ'⟩
    have v : CrossoverValid n (l n) (ks n) := ⟨hn,hl,hd,hκ,hκ'⟩
    let P := nearCoupling n (l n) (ks n)
    let : IsProbabilityMeasure P := nearCoupling_prob (l:=l n) hn ⟨hκ.le,hκ'⟩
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
    simpa only [g,p,e,comparisonCDF,comparisonError,safeNearCoupling,ite_eq_left v,hQ,measureReal_def] using hB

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
  simp only [comparisonCDF,safeNearCoupling,safeNearChiProduct,ite_eq_left v,measureReal_def]
  exact congrArg ENNReal.toReal he

lemma safeNearChiProduct_ae_pos {n l : ℕ} {κ : ℝ} (h : CrossoverValid n l κ)
    (hχ : ∀ᵐ x ∂chiSquaredLaw (n-l:ℕ), 0<x) :
    ∀ᵐ p ∂safeNearChiProduct n l κ, 0<p.2/((n-l:ℕ):ℝ) := by
  let : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  let : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  rw [safeNearChiProduct,ite_eq_left h,nearChiProduct]
  have hs : ∀ᵐ p ∂(Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ)).prod (chiSquaredLaw (n-l:ℕ)), 0<p.2 := by
    exact (measurePreserving_snd (μ:=Measure.pi (fun _ : Fin l => Quartic.oneSlope n κ))
      (ν:=chiSquaredLaw (n-l:ℕ))).quasiMeasurePreserving.ae hχ
  filter_upwards [hs] with p hp
  exact div_pos hp (crossoverCodim_pos h)

lemma safeNearChiProduct_survival {n l : ℕ} {κ z : ℝ} (h : CrossoverValid n l κ)
    : (safeNearChiProduct n l κ).real {p | z≤p.2/((n-l:ℕ):ℝ)} =
      (chiSquaredLaw (n-l:ℕ)).real {x | z≤x/((n-l:ℕ):ℝ)} := by
  let : IsProbabilityMeasure (Quartic.oneSlope n κ) :=
    Quartic.oneSlope_probability h.1 ⟨h.2.2.2.1.le,h.2.2.2.2⟩
  let : IsProbabilityMeasure (chiSquaredLaw (n-l:ℕ)) := crossoverChi_probability h
  let S : Set ℝ := {x | z≤x/((n-l:ℕ):ℝ)}
  have he : {p : (Fin l→ℝ)×ℝ | z≤p.2/((n-l:ℕ):ℝ)} = (univ : Set (Fin l→ℝ)) ×ˢ S := by
    ext ⟨p,x⟩; simp [S]
  simp only [safeNearChiProduct,ite_eq_left h,he,nearChiProduct,measureReal_def,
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
