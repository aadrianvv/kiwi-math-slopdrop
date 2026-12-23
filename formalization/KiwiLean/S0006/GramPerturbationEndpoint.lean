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
  have hm : 2<m := by
    change (2:ℝ)<(Fintype.card I:ℝ)
    exact_mod_cast (show 2<Fintype.card I by omega)
  have hd : 2<d := by
    change (2:ℝ)<((Fintype.card I-k:ℕ):ℝ)
    exact_mod_cast (show 2<Fintype.card I-k by omega)
  have hc' : 0<c := div_pos (by norm_num) (sub_pos.mpr hm)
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
  have htrace : (∫ w : J→EuclideanSpace ℝ I, (∑ i, (Matrix.gram ℝ w)⁻¹ i i) ∂W)=
      (k+1:ℝ)*((m-2)/(d-2)) := sphericalGram_trace_mean (I:=I) hk
  rw [hf2e,htrace] at eqA
  rw [hb2e,htrace] at eqB
  have rel : (∫ p, B p ∂P) ≤ c*(∫ p, A p ∂P) := by
    rw [eqA,eqB]
    have hbnd : (∫ r, g r^2 ∂V)≤c := reciprocal_chi_error_bound hm
    have aux : 0 ≤ (∫ x : ℝ, x^2 ∂μ) := integral_nonneg fun _=>sq_nonneg _
    have ht : 0 ≤ (k+1:ℝ)*((m-2)/(d-2)) :=
      mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hd.le))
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
    filter_upwards [heq] with p hp
    change |inverseGramQ p.1 (h p+δ p)-A p|=|A p-coupledGaussianQ p|
    rw [hp,abs_sub_comm]
  have bound := mean_inverseGramQ_relative P (fun p=>p.1) h δ hw intA intB hc' rel
  change (∫ p, |inverseGramQ p.1 (h p+δ p)-A p| ∂P)≤
    (2*Real.sqrt c+c)*(∫ p, A p ∂P) at bound
  rw [integral_congr_ae ae',eqA] at bound
  refine ⟨?_,bound⟩
  apply (((intA.const_mul (1:ℝ)).add (intB.const_mul (1+(1:ℝ)⁻¹)))).mono'
    ((continuous_abs.measurable.comp (measurable_coupledOriginalQ.sub measurable_coupledGaussianQ)).aestronglyMeasurable)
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

#print axioms KiwiLean.S0006.gramCoupling_L1_error_nat
