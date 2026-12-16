import KiwiLean.R552.ComplexTiltNormalizer
import KiwiLean.R552.ComplexVacancyTail
import KiwiLean.R552.BernoulliArcComparison
import KiwiLean.R552.GrowingTransferParameters

/-! # The short-arc comparison for actual tilted Bernoulli products -/

set_option autoImplicit false

open Set Finset Filter Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def vacancyTruncation (P Q : Multiset ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N+1), monomial j (vacancyLogCoeff P Q j)

private theorem truncation_degree (P Q : Multiset ℝ) (N : ℕ) :
    (vacancyTruncation P Q N).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold vacancyTruncation
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [coeff_monomial,show j≠k by omega,ite_false]

private theorem truncation_eval (P Q : Multiset ℝ) (N : ℕ) (z : ℂ) :
    (vacancyTruncation P Q N).eval₂ Complex.ofRealHom z =
      ∑ j ∈ Finset.range (N+1), (vacancyLogCoeff P Q j:ℂ)*z^j := by
  simp only [vacancyTruncation,eval₂_finsetSum,eval₂_monomial]
  rfl

private theorem truncation_zero (P Q : Multiset ℝ) (N : ℕ) :
    (vacancyTruncation P Q N).eval₂ Complex.ofRealHom 0 = 0 := by
  rw [truncation_eval,Finset.sum_range_succ']
  simp [vacancyLogCoeff,rateLogCoeff]

theorem validRates_tiltedRates (p : Multiset ℝ) (hp : ∀ a ∈ p, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : validRates (tiltedRates p x) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
  exact ⟨bernoulliParam_nonneg (hp a ha) hx,(bernoulliParam_lt_one (hp a ha) hx).le⟩

theorem sumVacancies_tiltedRates (p : Multiset ℝ) (x : ℝ) :
    sumVacancies (tiltedRates p x) = tiltedVacancies p x := by
  rw [tiltedVacancies_eq]
  simp only [sumVacancies,tiltedRates,Multiset.map_map,Function.comp_def]

theorem exp_neg_mul_le_one_sub_exp_neg {D : ℝ} :
    Real.exp (-D)*D ≤ 1-Real.exp (-D) := by
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp D) (Real.exp_pos (-D)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  linarith only [H]

theorem vacancyLog_short_arc (p q : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a) (hcard : p.card=q.card)
    {x t : ℝ} (hx : 0 < x) {A : ℕ} (ht : AdmissibleTransfer A t)
    (hD : ∀ y > 0, 0 ≤ logRateGap p q y)
    (hmono : MonotoneOn (logRateGap p q) (Ici 0))
    (hVac : tiltedVacancies p x+tiltedVacancies q x ≤ transferVacancyConstant*t^64)
    (hGap : 1/t^A ≤ logRateGap p q x) (hUpper : logRateGap p q x ≤ t)
    {θ : ℝ} (hθ : |θ| ≤ transferRadius t) :
    ‖(Real.exp (-logRateGap p q x):ℂ)*
      (bernoulliCF (tiltedRates q x) θ-bernoulliCF (tiltedRates p x) θ)‖ ≤
      2*(1-Real.exp (-logRateGap p q x))*transferError t := by
  let P := tiltedRates p x
  let Q := tiltedRates q x
  let D := logRateGap p q x
  let r := Real.exp (-D)
  let N := transferCutoff t
  let E := transferRemainder t
  let T := vacancyTruncation P Q N
  let F (z : ℂ) := centeredRateLog Q z-centeredRateLog P z
  let z := unitPhase θ-1
  let K := polynomialArcScale N
  let η := transferError t
  have hPos : 0 < t := by linarith only [ht.one_le]
  have hD₀ : 0 ≤ D := hD x hx
  have hD₁ : 0 < D := (by positivity : 0<1/t^A).trans_le hGap
  have hr : 0 < r := Real.exp_pos _
  have hP : validRates P := validRates_tiltedRates p hp hx.le
  have hQ : validRates Q := validRates_tiltedRates q hq hx.le
  have hc : P.card=Q.card := by simpa only [P,Q,tiltedRates,Multiset.card_map] using hcard
  have hV : sumVacancies P+sumVacancies Q ≤ transferVacancyConstant*t^64 := by
    simpa only [P,Q,sumVacancies_tiltedRates] using hVac
  have hE : E ≤ D/t^16 := ht.remainder_small.trans (by
    rw [pow_add,← div_div]
    exact div_le_div_of_nonneg_right hGap (by positivity))
  have hE' : E ≤ D := hE.trans ((div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ ht.one_le : 1≤t^16) hD₀))
  have hE₀ : 0 ≤ E := by have := transferVacancyConstant_pos; dsimp [E,transferRemainder]; positivity
  have hEta : 0 ≤ η := by dsimp [η,transferError]; positivity
  have hK : 0 ≤ K := by dsimp [K,polynomialArcScale]; positivity
  have hρ : transferRadius t ≤ 1/4 := ht.radius_le.trans (min_le_left _ _)
  have hz : ‖z‖ ≤ 2*transferRadius t := (norm_unitPhase_sub_one_le
    (hθ.trans (hρ.trans (by norm_num)))).trans (by linarith only [hθ])
  have hz' : ‖z‖ ≤ 1/2 := hz.trans (by linarith only [hρ])
  have hTail {w : ℂ} (hw : ‖w‖ ≤ 1/2) : ‖F w-T.eval₂ Complex.ofRealHom w‖ ≤ E := by
    dsimp only [F,T]
    rw [truncation_eval]
    refine (vacancyLogCoeff_tail hP hQ hc hw N).trans ?_
    simpa only [E,transferRemainder,N,mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ)≤2))
        (by positivity : 0 ≤ (1/2:ℝ)^(N+1))
  have hReal (y : ℝ) (hy : y ∈ Icc (-(1/2):ℝ) 0) : |T.eval y| ≤ D+E := by
    have hhy : ‖(y:ℂ)‖ ≤ 1/2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hy.2]; linarith only [hy.1]
    have hY : 0 < x*(1+y) := mul_pos hx (by linarith only [hy.1])
    have hY' : x*(1+y) ≤ x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith only [hy.2] : 1+y≤1) hx.le
    have hG₀ := hD _ hY
    have hG₁ := hmono (Set.mem_Ici.mpr hY.le) (Set.mem_Ici.mpr hx.le) hY'
    have hF : ‖F (y:ℂ)‖ ≤ D := by
      dsimp only [F,P,Q,D]
      rw [centeredRateLog_tilt_gap p q hp hq hx hy.1 hy.2,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hG₁)]
      linarith only [hG₀]
    have hTT : ‖T.eval₂ Complex.ofRealHom (y:ℂ)‖ = |T.eval y| := by
      change ‖T.eval₂ Complex.ofRealHom (Complex.ofRealHom y)‖ = _
      rw [Polynomial.eval₂_hom]
      change ‖((T.eval y:ℝ):ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_eq_abs]
    have hTail' : ‖T.eval₂ Complex.ofRealHom (y:ℂ)-F (y:ℂ)‖ ≤ E := by
      rw [norm_sub_rev]
      exact hTail hhy
    have H := (norm_add_le (F (y:ℂ)) (T.eval₂ Complex.ofRealHom (y:ℂ)-F (y:ℂ))).trans
      (add_le_add hF hTail')
    rw [show F (y:ℂ)+(T.eval₂ Complex.ofRealHom (y:ℂ)-F (y:ℂ)) =
      T.eval₂ Complex.ofRealHom (y:ℂ) by ring,hTT] at H
    exact H
  have hArc := polynomial_arc_difference (truncation_degree P Q N) (add_nonneg hD₀ hE₀)
    hReal (calc
      polynomialArcScale N*‖z‖ ≤ K*(2*transferRadius t) := mul_le_mul_of_nonneg_left hz hK
      _ = 2*polynomialArcScale N*transferRadius t := by dsimp [K]; ring
      _ ≤ _ := ht.poly_scale)
  rw [show T.eval₂ Complex.ofRealHom 0 = 0 by exact truncation_zero P Q N,sub_zero] at hArc
  have hSmall : ‖F z‖ ≤ D*η := by
    have H := (norm_add_le (F z-T.eval₂ Complex.ofRealHom z) (T.eval₂ Complex.ofRealHom z)).trans
      (add_le_add (hTail hz') hArc)
    rw [sub_add_cancel] at H
    refine H.trans ?_
    have h1 : 2*(D+E)*K*‖z‖ ≤ 2*(2*D)*K*(2*transferRadius t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hE'] :
        2*(D+E)≤2*(2*D)) hK) hz (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (transferError_controls ht.one_le) hD₀
    have h3 : E ≤ D*(1/t^16) := by simpa only [div_eq_mul_inv,one_mul] using hE
    dsimp only [η,K] at *
    linarith only [h1,h3,h2]
  have hSmall₁ : ‖F z‖ ≤ 1 := hSmall.trans ((mul_le_mul_of_nonneg_right hUpper hEta).trans ht.exp_arg_small)
  have hRel : Complex.exp (F z)*bernoulliCF P θ = bernoulliCF Q θ := by
    rw [bernoulliCF_eq_rateProduct,bernoulliCF_eq_rateProduct]
    exact rateProduct_relation hP hQ (hz'.trans_lt (by norm_num))
  change ‖(r:ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)‖ ≤ 2*(1-r)*η
  rw [show bernoulliCF Q θ-bernoulliCF P θ = (Complex.exp (F z)-1)*bernoulliCF P θ by
    rw [sub_mul,one_mul,hRel],norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le]
  have hCF := norm_bernoulliCF_le_one hP θ
  have hEx := Complex.norm_exp_sub_one_le hSmall₁
  calc
    _ ≤ r*((2*(D*η))*1) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hEx.trans (mul_le_mul_of_nonneg_left hSmall (by norm_num))) hCF
        (norm_nonneg _) (by positivity)) hr.le
    _ = 2*(r*D)*η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_neg_mul_le_one_sub_exp_neg
      (by norm_num)) hEta

#print axioms vacancyLog_short_arc

end KiwiLean.R552

