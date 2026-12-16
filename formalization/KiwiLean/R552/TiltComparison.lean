import KiwiLean.R552.BlockReferenceTilt

/-! # Mean-vacancy and variance comparisons on short activity intervals -/

set_option autoImplicit false

open Set Filter Finset Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def tiltedVacancies (s : Multiset ℝ) (x : ℝ) : ℝ := (s.card:ℝ)-tiltedMean s x

def logRateGap (p q : Multiset ℝ) (x : ℝ) : ℝ :=
  Real.log ((ratePolynomial q).eval x)-Real.log ((ratePolynomial p).eval x)

private theorem vacant_cons (a : ℝ) (s : Multiset ℝ) (x : ℝ) :
    tiltedVacancies (a ::ₘ s) x = 1-bernoulliParam a x+tiltedVacancies s x := by
  simp only [tiltedVacancies,Multiset.card_cons,Nat.cast_succ,tiltedMean,tiltedRates,bernoulliMean,
    Multiset.map_cons,Multiset.sum_cons]
  ring

theorem tiltedVacancies_eq (s : Multiset ℝ) (x : ℝ) :
    tiltedVacancies s x = (s.map (fun a => 1-bernoulliParam a x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tiltedVacancies,tiltedMean,tiltedRates,bernoulliMean]
  | cons a t ih => rw [vacant_cons,ih,Multiset.map_cons,Multiset.sum_cons]

private theorem bernoulliParam_mono_of_nonneg {a x y : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    bernoulliParam a x ≤ bernoulliParam a y := by
  have H := mul_le_mul_of_nonneg_left hxy ha
  have hy : 0 ≤ y := hx.trans hxy
  unfold bernoulliParam
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [H])

theorem tiltedVacancies_activity_bounds (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    {x y : ℝ} (hx : 0 ≤ x) (hL : x/2 ≤ y) (hU : y ≤ x) :
    tiltedVacancies s x ≤ tiltedVacancies s y ∧
      tiltedVacancies s y ≤ 2*tiltedVacancies s x := by
  have hy : 0 ≤ y := (by positivity : 0 ≤ x/2).trans hL
  induction s using Multiset.induction_on with
  | empty => simp [tiltedVacancies,tiltedMean,tiltedRates,bernoulliMean]
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hT := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    rw [vacant_cons,vacant_cons]
    refine ⟨?_,?_⟩
    · exact add_le_add (sub_le_sub_left (bernoulliParam_mono_of_nonneg ha hy hU) 1) hT.1
    · have hU' : (1+a*y)⁻¹ ≤ 2*(1+a*x)⁻¹ := by
        rw [← one_div (1+a*y),← div_eq_mul_inv]
        have H := mul_le_mul_of_nonneg_left hL ha
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [H])
      have H : 1-bernoulliParam a y ≤ 2*(1-bernoulliParam a x) := by
        simpa only [bernoulliParam_compl ha hx,bernoulliParam_compl ha hy] using hU'
      linarith only [H,hT.2]

private theorem bernoulliVariance_param {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    bernoulliParam a x*(1-bernoulliParam a x) = a*x/(1+a*x)^2 := by
  rw [bernoulliParam_compl ha hx]
  unfold bernoulliParam
  field_simp [show 1+a*x ≠ 0 by positivity]

private theorem bernoulliVariance_activity_bounds {a x y : ℝ} (ha : 0 ≤ a)
    (hy : 0 < y) (hyx : y ≤ x) :
    (y/x)*(bernoulliParam a x*(1-bernoulliParam a x)) ≤ bernoulliParam a y*(1-bernoulliParam a y) ∧
      bernoulliParam a y*(1-bernoulliParam a y) ≤ (x/y)*(bernoulliParam a x*(1-bernoulliParam a x)) := by
  have hx := hy.trans_le hyx
  rw [bernoulliVariance_param ha hy.le,bernoulliVariance_param ha hx.le]
  have hD₁ : 0 < 1+a*x := by positivity
  have hD₂ : 0 < 1+a*y := by positivity
  constructor
  · have H := mul_le_mul_of_nonneg_left hyx ha
    have H' : (1+a*y)^2 ≤ (1+a*x)^2 :=
      pow_le_pow_left₀ hD₂.le (by linarith only [H]) 2
    calc
      _ = a*y/(1+a*x)^2 := by field_simp [hx.ne',hD₁.ne'] 
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) H'
  · have HE : (y/x)*(1+a*x) ≤ 1+a*y := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hx).mpr
      linarith only [hyx]
    have HP : ((y/x)*(1+a*x))^2 ≤ (1+a*y)^2 := pow_le_pow_left₀ (by positivity) HE 2
    have hNE : (y/x)*(1+a*x) ≠ 0 := by positivity
    calc
      _ ≤ a*y/(((y/x)*(1+a*x))^2) := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero hNE) HP
      _ = _ := by field_simp [hx.ne',hy.ne',hD₁.ne'] 

private theorem tiltedVariance_eq (s : Multiset ℝ) (x : ℝ) :
    tiltedVariance s x = (s.map (fun a => bernoulliParam a x*(1-bernoulliParam a x))).sum := by
  simp only [tiltedVariance,tiltedRates,bernoulliVariance,Multiset.map_map,Function.comp_def]

theorem tiltedVariance_activity_bounds (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (y/x)*tiltedVariance s x ≤ tiltedVariance s y ∧ tiltedVariance s y ≤ (x/y)*tiltedVariance s x := by
  induction s using Multiset.induction_on with
  | empty => simp [tiltedVariance_eq]
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    simp only [tiltedVariance_eq,Multiset.map_cons,Multiset.sum_cons] at *
    have H := bernoulliVariance_activity_bounds ha hy hyx
    constructor <;> linarith only [H.1,H.2,ht.1,ht.2]

theorem logRateGap_hasDerivAt (p q : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun t => logRateGap p q (Real.exp t))
      (tiltedMean q (Real.exp b)-tiltedMean p (Real.exp b)) b :=
  (hasDerivAt_logRateProduct (s := q) rfl hq b).sub (hasDerivAt_logRateProduct (s := p) rfl hp b)

theorem logRateGap_deriv_hasDerivAt (p q : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun t => tiltedMean q (Real.exp t)-tiltedMean p (Real.exp t))
      (tiltedVariance q (Real.exp b)-tiltedVariance p (Real.exp b)) b :=
  (hasDerivAt_logTiltMean q hq b).sub (hasDerivAt_logTiltMean p hp b)

theorem tiltedVacancies_le_gap (p q : Multiset ℝ) (hc : p.card = q.card)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a) {x : ℝ} (hx : 0 < x)
    (hD : 0 ≤ logRateGap p q (x/2)) :
    tiltedVacancies p x ≤ 2*tiltedVacancies q x+logRateGap p q x/Real.log 2 := by
  let a := Real.log (x/2)
  let b := Real.log x
  let f (z : ℝ) := logRateGap p q (Real.exp z)
  let f' (z : ℝ) := tiltedMean q (Real.exp z)-tiltedMean p (Real.exp z)
  have he (z : ℝ) : HasDerivAt f (f' z) z := logRateGap_hasDerivAt p q hp hq z
  have ha : Real.exp a = x/2 := Real.exp_log (by positivity)
  have hb : Real.exp b = x := Real.exp_log hx
  have hAB : a < b := Real.log_lt_log (by positivity) (by linarith only [hx])
  obtain ⟨z,hz,hE⟩ := exists_hasDerivAt_eq_slope f f' hAB
    (fun z hz => (he z).continuousAt.continuousWithinAt) (fun z hz => he z)
  have hzL : x/2 ≤ Real.exp z := by rw [← ha]; exact Real.exp_le_exp.mpr hz.1.le
  have hzU : Real.exp z ≤ x := by rw [← hb]; exact Real.exp_le_exp.mpr hz.2.le
  have hQ := (tiltedVacancies_activity_bounds q hq hx.le hzL hzU).2
  have hP := (tiltedVacancies_activity_bounds p hp hx.le hzL hzU).1
  have hc' : (p.card:ℝ)=q.card := by exact_mod_cast hc
  have h' : tiltedVacancies p x - 2*tiltedVacancies q x ≤ f' z := by
    have H : f' z = tiltedVacancies p (Real.exp z)-tiltedVacancies q (Real.exp z) := by
      unfold f' tiltedVacancies
      linarith only [hc']
    rw [H]
    linarith only [hP,hQ]
  have hLen : b-a = Real.log 2 := by
    dsimp [a,b]
    rw [Real.log_div hx.ne' (by norm_num)]
    ring
  have hF : f' z ≤ logRateGap p q x/Real.log 2 := by
    rw [hE,hLen]
    dsimp only [f]
    rw [ha,hb]
    exact div_le_div_of_nonneg_right (by linarith only [hD]) (Real.log_pos (by norm_num)).le
  linarith only [h',hF]

#print axioms tiltedVacancies_le_gap

end KiwiLean.R552
