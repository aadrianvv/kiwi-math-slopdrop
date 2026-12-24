import KiwiLean.R552.BlockVacancyVariance
import KiwiLean.R552.TiltedLogMoments

/-! # The actual reference tilt: existence, variance and activity bounds -/

set_option autoImplicit false

open Set Filter Finset Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def ratePolynomial (s : Multiset ℝ) : ℝ[X] :=
  (s.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod

theorem ratePolynomial_coeff_zero (s : Multiset ℝ) : (ratePolynomial s).coeff 0 = 1 := by
  simp only [ratePolynomial,coeff_zero_eq_eval_zero,eval_multiset_prod,Multiset.map_map,
    Function.comp_def,eval_add,eval_one,eval_mul,eval_X,mul_zero,add_zero,Multiset.prod_map_one]

theorem ratePolynomial_coeff_one (s : Multiset ℝ) :
    (ratePolynomial s).coeff 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [ratePolynomial,Polynomial.coeff_one]
  | cons a t ih =>
    rw [show ratePolynomial (a ::ₘ t) = (1+Polynomial.C a*X)*ratePolynomial t by
      simp only [ratePolynomial,Multiset.map_cons,Multiset.prod_cons]]
    have hX := Polynomial.coeff_X_mul (ratePolynomial t) 0
    rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,hX,
      ratePolynomial_coeff_zero,ih,mul_one,Multiset.sum_cons,add_comm]

theorem tiltedMean_le_mul_rateSum (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) :
    tiltedMean s x ≤ x*s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tiltedMean,tiltedRates,bernoulliMean]
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have H : bernoulliParam a x ≤ x*a := by
      unfold bernoulliParam
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (a*x)]
    simp only [tiltedMean,tiltedRates,bernoulliMean,Multiset.map_cons,Multiset.sum_cons,mul_add] at *
    exact add_le_add H (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)))

private theorem ratePolynomial_repeat (s : Multiset ℝ) (q : ℕ) :
    ratePolynomial (q • s) = (ratePolynomial s)^q := by
  induction q with
  | zero => simp [ratePolynomial]
  | succ q ih =>
    rw [succ_nsmul,pow_succ]
    change ((q • s+s).map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod = _
    rw [Multiset.map_add, Multiset.prod_add,← ih]
    rfl

private theorem tiltedMean_repeat (s : Multiset ℝ) (q : ℕ) (x : ℝ) :
    tiltedMean (q • s) x = (q:ℝ)*tiltedMean s x := by
  induction q with
  | zero => simp [tiltedMean,tiltedRates,bernoulliMean]
  | succ q ih =>
    have HE : tiltedMean (q • s+s) x = tiltedMean (q • s) x + tiltedMean s x := by
      simp only [tiltedMean,tiltedRates,bernoulliMean,Multiset.map_add,Multiset.sum_add]
    rw [succ_nsmul,HE,ih,Nat.cast_succ,add_mul,one_mul]

private theorem tiltedVariance_repeat (s : Multiset ℝ) (q : ℕ) (x : ℝ) :
    tiltedVariance (q • s) x = (q:ℝ)*tiltedVariance s x := by
  induction q with
  | zero => simp [tiltedVariance,tiltedRates,bernoulliVariance]
  | succ q ih =>
    have HE : tiltedVariance (q • s+s) x = tiltedVariance (q • s) x + tiltedVariance s x := by
      simp only [tiltedVariance,tiltedRates,bernoulliVariance,Multiset.map_add,Multiset.sum_add]
    rw [succ_nsmul,HE,ih,Nat.cast_succ,add_mul,one_mul]

private theorem rateCard_repeat (s : Multiset ℝ) (q : ℕ) : (q • s).card = q*s.card := by
  induction q with
  | zero => simp
  | succ q ih => rw [succ_nsmul,Multiset.card_add,ih,Nat.succ_mul]

private theorem mem_rate_repeat {s : Multiset ℝ} {a : ℝ} {q : ℕ} (h : a ∈ q • s) : a ∈ s := by
  induction q with
  | zero => simp at h
  | succ q ih =>
    rw [succ_nsmul,Multiset.mem_add] at h
    exact h.elim ih id

theorem realMatchingPolynomial_block_pow (q d : ℕ) :
    realMatchingPolynomial (blockGraph q d) = (realMatchingPolynomial (blockGraph 1 d))^q := by
  simp only [realMatchingPolynomial_eq_map,matchingPolynomial_blockGraph,pow_one,Polynomial.map_pow]

private theorem bernoulliMean_compl (s : Multiset ℝ) :
    bernoulliMean (s.map fun p => 1-p) = (s.card:ℝ)-bernoulliMean s := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliMean]
  | cons a s ih =>
    unfold bernoulliMean at *
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ]
    rw [ih]
    ring

private theorem bernoulliVariance_compl (s : Multiset ℝ) :
    bernoulliVariance (s.map fun p => 1-p) = bernoulliVariance s := by
  simp only [bernoulliVariance,Multiset.map_map,Function.comp_def,sub_sub_cancel]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => mul_comm _ _)

private theorem blockVacancy_moments_tilt {d : ℕ} {s : Multiset ℝ}
    (hP : realMatchingPolynomial (blockGraph 1 d) = ratePolynomial s)
    (hs : ∀ a ∈ s, 0 ≤ a) (hc : s.card = d) {x : ℝ} (hx : 0 ≤ x) :
    blockVacancyMean d x = (d:ℝ)-tiltedMean s x ∧ blockVacancyVariance d x = tiltedVariance s x := by
  let r := tiltedRates s x
  let u := r.map (fun p => 1-p)
  have he : tiltedPoly (realMatchingPolynomial (blockGraph 1 d)) x = bernoulliPGF r := by
    simpa only [bernoulliPGF,r,tiltedRates,Multiset.map_map,Function.comp_def] using
      tiltedPoly_of_positive_factors (realMatchingPolynomial (blockGraph 1 d)) s hP hs hx
  have hc' : r.card = d := by simpa only [r,tiltedRates,Multiset.card_map] using hc
  have hp : blockVacancyPGF d x = bernoulliPGF u := by
    rw [blockVacancyPGF,he,← hc',reflect_bernoulliPGF]
  have hu : u.card = d := by simpa only [u,Multiset.card_map] using hc'
  have H := bernoulliPGF_moments u
  rw [hu,← hp] at H
  have hμ : blockVacancyMean d x = bernoulliMean u := H.2.1
  have hv : blockVacancyVariance d x = bernoulliVariance u := by
    rw [blockVacancyVariance,hμ,H.2.2.1,add_sub_cancel_left]
  refine ⟨?_,?_⟩
  · rw [hμ]
    change bernoulliMean (r.map (fun p => 1-p)) = (d:ℝ)-bernoulliMean r
    rw [bernoulliMean_compl,hc']
  · rw [hv]
    exact bernoulliVariance_compl r

private theorem blockPolynomial_pow_coeff_one (q d : ℕ) :
    (blockPolynomial d^q).coeff 1 = q*d^2 := by
  induction q with
  | zero => simp [Polynomial.coeff_one]
  | succ q ih =>
    have H0 : (blockPolynomial d^q).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero]
      simp
    rw [pow_succ,Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ,ih,H0,Nat.succ_mul,add_comm]

/-- At the tilted model mean k, the total variance controls the
distance to the perfect endpoint, uniformly in degree and block count. -/
theorem exists_block_reference_tilt_of_factor {q d k L : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hL : 0 < L) (hkL : q*d ≤ L*k) (hkU : k < q*d) :
    ∃ (x : ℝ) (rates : Multiset ℝ), 0 < x ∧ (∀ a ∈ rates, 0 < a) ∧ rates.card=q*d ∧
      realMatchingPolynomial (blockGraph q d) = ratePolynomial rates ∧
      tiltedMean rates x = (k:ℝ) ∧
      (k:ℝ)*((q*d:ℕ)-k:ℕ)/(3*(q:ℝ)*d) ≤ tiltedVariance rates x ∧
      tiltedVariance rates x ≤ ((q*d:ℕ)-k:ℕ) ∧
      (d:ℝ)/((L:ℝ)*(1+((q*d:ℕ)-k:ℕ))^2) ≤ x ∧
      1/((L:ℝ)*(d:ℝ)) ≤ x := by
  let M := q*d
  let D := (d:ℝ)
  let Q := (q:ℝ)
  let S := (M-k:ℕ)
  let σ := (S:ℝ)
  have hdR : 0 < D := by dsimp [D]; exact_mod_cast hd
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hqR : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have hq1 : 1 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hk => by
    rw [hk,Nat.mul_zero] at hkL
    exact (Nat.not_le_of_lt (Nat.mul_pos hq hd)) hkL)
  obtain ⟨s,hS,hcard,hPoly⟩ := realMatchingPolynomial_factors (blockGraph 1 d)
  have hc : s.card = d := hcard.trans (realMatchingDegree_oneBlock d)
  let rates := q • s
  have hcardR : rates.card = M := by rw [rateCard_repeat,hc]
  have hr (a : ℝ) (ha : a ∈ rates) : 0 < a := hS a (mem_rate_repeat ha)
  have hPolyR : realMatchingPolynomial (blockGraph q d) = ratePolynomial rates := by
    exact (realMatchingPolynomial_block_pow q d).trans (by rw [ratePolynomial_repeat,hPoly]; rfl)
  obtain ⟨x,hx,hxk⟩ := exists_positive_tilt rates hr (by exact_mod_cast hk0 : 0 < (k:ℝ))
    (by rw [hcardR]; exact_mod_cast hkU : (k:ℝ) < rates.card)
  let ν := blockVacancyMean d x
  let v := blockVacancyVariance d x
  have hLocal := blockVacancy_moments_tilt (hP := hPoly) (fun a ha => (hS a ha).le) hc hx.le
  have hK : (k:ℝ) = Q*(D-ν) := by
    rw [← hxk,tiltedMean_repeat]
    dsimp [Q,D,ν]
    linarith only [congrArg ((q:ℝ)* ·) hLocal.1]
  have hV : tiltedVariance rates x = Q*v := by rw [tiltedVariance_repeat,← hLocal.2]
  have hσ : σ = Q*ν := by
    dsimp [σ,S,M]
    rw [Nat.cast_sub hkU.le,Nat.cast_mul]
    linarith only [hK]
  have ⟨hν,hv,hvν⟩ := blockVacancy_mean_variance_bounds d hx
  change 0 ≤ ν at hν
  change 0 ≤ v at hv
  change v ≤ ν at hvν
  have hνs : ν ≤ σ := by rw [hσ]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hν
  refine ⟨x,rates,hx,hr,hcardR,hPolyR,hxk,?_,?_,?_,?_⟩
  · change (k:ℝ)*σ/(3*Q*D) ≤ tiltedVariance rates x
    rw [hK,hσ,hV]
    calc
      _ = Q*(ν*(D-ν)/(3*D)) := by field_simp [hqR.ne',hdR.ne']
      _ ≤ Q*v := mul_le_mul_of_nonneg_left (blockVacancy_variance_lower hd hx) hqR.le
  · change tiltedVariance rates x ≤ σ
    rw [hσ,hV]
    exact mul_le_mul_of_nonneg_left hvν hqR.le
  · change D/((L:ℝ)*(1+σ)^2) ≤ x
    have HD : Q*D ≤ (L:ℝ)*(k:ℝ) := by dsimp [Q,D]; exact_mod_cast hkL
    have HD' : D/(L:ℝ) ≤ D-ν := by
      apply le_of_mul_le_mul_left _ hqR
      rw [← hK,← mul_div_assoc]
      exact (div_le_iff₀ hLR).mpr (by linarith only [HD])
    exact blockVacancy_tilt_lower_of_factor hx hLR hνs HD'
  · have Hs : rates.sum = Q*D^2 := by
      rw [← ratePolynomial_coeff_one,← hPolyR,realMatchingPolynomial_eq_map,
        coeff_map,coeff_matchingPolynomial,matchingCount_blockGraph]
      rw [blockPolynomial_pow_coeff_one]
      push_cast
      rfl
    have H := tiltedMean_le_mul_rateSum rates (fun a ha => (hr a ha).le) hx.le
    rw [hxk,Hs] at H
    have HK : Q*D ≤ (L:ℝ)*(k:ℝ) := by dsimp [Q,D]; exact_mod_cast hkL
    have H' := mul_le_mul_of_nonneg_left H hLR.le
    apply (div_le_iff₀ (by positivity : 0 < (L:ℝ)*D)).mpr
    apply le_of_mul_le_mul_left _ (mul_pos hqR hdR)
    nlinarith only [H',HK]

theorem exists_block_reference_tilt {q d k : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hkL : q*d ≤ 6*k) (hkU : k < q*d) :
    ∃ (x : ℝ) (rates : Multiset ℝ), 0 < x ∧ (∀ a ∈ rates, 0 < a) ∧ rates.card=q*d ∧
      realMatchingPolynomial (blockGraph q d) = ratePolynomial rates ∧
      tiltedMean rates x = (k:ℝ) ∧
      (k:ℝ)*((q*d:ℕ)-k:ℕ)/(3*(q:ℝ)*d) ≤ tiltedVariance rates x ∧
      tiltedVariance rates x ≤ ((q*d:ℕ)-k:ℕ) ∧
      (d:ℝ)/(6*(1+((q*d:ℕ)-k:ℕ))^2) ≤ x ∧
      1/(6*(d:ℝ)) ≤ x := by
  simpa only [Nat.cast_ofNat] using exists_block_reference_tilt_of_factor hq hd (L := 6) (by norm_num) hkL hkU

#print axioms exists_block_reference_tilt

end KiwiLean.R552
