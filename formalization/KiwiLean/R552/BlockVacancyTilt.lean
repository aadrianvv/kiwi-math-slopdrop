import KiwiLean.R552.BernoulliMoments
import KiwiLean.R552.MatchingReversedFactors

/-! # The exact vacancy law of a tilted complete bipartite block -/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Nat Classical
noncomputable section
namespace KiwiLean.R552

private theorem linearBernoulli_degree (p : ℝ) :
    (Polynomial.C (1-p)+Polynomial.C p*X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

theorem reflect_bernoulliPGF (s : Multiset ℝ) :
    reflect s.card (bernoulliPGF s) = bernoulliPGF (s.map (fun p => 1-p)) := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliPGF]
  | cons p s ih =>
    have H : reflect 1 (Polynomial.C (1-p)+Polynomial.C p*X) =
        Polynomial.C (1-(1-p))+Polynomial.C (1-p)*X := by
      simp only [reflect_add,reflect_C,reflect_C_mul,reflect_one_X,mul_one,pow_one,sub_sub_cancel]
      rw [add_comm]
    have Hcons (a : ℝ) (r : Multiset ℝ) :
        bernoulliPGF (a ::ₘ r) = (Polynomial.C (1-a)+Polynomial.C a*X)*bernoulliPGF r := by
      simp only [bernoulliPGF,Multiset.map_cons,Multiset.prod_cons]
    simp only [Multiset.map_cons,Multiset.card_cons,Hcons]
    rw [Nat.add_comm s.card 1,reflect_mul _ _ (linearBernoulli_degree p) (bernoulliPGF_degree_le s),H,ih]

theorem realMatchingDegree_oneBlock (d : ℕ) :
    (realMatchingPolynomial (blockGraph 1 d)).natDegree = d := by
  apply le_antisymm
  · have hn : Fintype.card (BlockVertices 1 d) ≤ 2*d := by simp [BlockVertices,two_mul]
    exact realMatchingPolynomial_degree_le _ hn
  · apply le_natDegree_of_ne_zero
    simp [realMatchingPolynomial_eq_map,Nat.factorial_ne_zero]

def blockVacancyPGF (d : ℕ) (x : ℝ) : ℝ[X] :=
  reflect d (tiltedPoly (realMatchingPolynomial (blockGraph 1 d)) x)

theorem blockVacancyPGF_factors (d : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ p : Multiset ℝ, p.card = d ∧ (∀ t ∈ p, 0 < t ∧ t < 1) ∧ blockVacancyPGF d x = bernoulliPGF p := by
  obtain ⟨s,hs,hcard,_,htilt⟩ := actual_matching_tilt_factors (blockGraph 1 d) hx
  let p := s.map (fun a => 1-bernoulliParam a x)
  have hc : s.card = d := hcard.trans (realMatchingDegree_oneBlock d)
  refine ⟨p,by simpa only [p,Multiset.card_map] using hc,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp ht
    exact ⟨sub_pos.mpr (bernoulliParam_lt_one (hs a ha).le hx.le),
      sub_lt_self _ (bernoulliParam_pos (hs a ha) hx)⟩
  · let r := s.map (fun a => bernoulliParam a x)
    have hR : tiltedPoly (realMatchingPolynomial (blockGraph 1 d)) x = bernoulliPGF r := by
      simpa only [bernoulliPGF,r,Multiset.map_map,Function.comp_def] using htilt
    unfold blockVacancyPGF
    rw [hR,show d = r.card by simpa only [r,Multiset.card_map] using hc.symm,reflect_bernoulliPGF]
    simp only [r,p,Multiset.map_map,Function.comp_def]

theorem blockVacancy_coeff {d j : ℕ} (hj : j ≤ d) (x : ℝ) :
    (blockVacancyPGF d x).coeff j =
      ((d.choose j:ℝ)^2*((d-j).factorial:ℝ))*x^(d-j)/matchValue (blockGraph 1 d) x := by
  simp only [blockVacancyPGF,coeff_reflect,revAt_le hj,coeff_tiltedPoly,realMatchingPolynomial_eq_map,
    coeff_map,coeff_matchingPolynomial,matchingCount_blockGraph,pow_one,coeff_blockPolynomial,
    Nat.choose_symm hj,map_mul,map_pow,matchValue]
  rfl

private theorem blockVacancy_coeff_succ {d t : ℕ} (ht : t < d) {x : ℝ} :
    x*((t:ℝ)+1)^2*(blockVacancyPGF d x).coeff (t+1) =
      ((d:ℝ)-t)*(blockVacancyPGF d x).coeff t := by
  let a := (d.choose (t+1):ℝ)
  let b := (d.choose t:ℝ)
  let c := ((d-(t+1)).factorial:ℝ)
  let Z := matchValue (blockGraph 1 d) x
  have HN : d-t = d-(t+1)+1 := by omega
  have hpow : x^(d-t) = x^(d-(t+1))*x :=
    (congrArg (fun n : ℕ => x^n) HN).trans (pow_succ _ _)
  have hfact : ((d-t).factorial:ℝ) = ((d:ℝ)-t)*c := by
    have H : (d-t).factorial = (d-t)*(d-(t+1)).factorial := by
      conv_lhs => rw [HN,Nat.factorial_succ]
      rw [← HN]
    have HC : ((d-t).factorial:ℝ) = ((d-t:ℕ):ℝ)*c := by dsimp [c]; exact_mod_cast H
    simpa only [Nat.cast_sub ht.le] using HC
  have hCh : a*((t:ℝ)+1) = b*((d:ℝ)-t) := by
    dsimp [a,b]
    have H := Nat.choose_succ_right_eq d t
    have hh : (d.choose (t+1):ℝ)*((t+1:ℕ):ℝ) =
        (d.choose t:ℝ)*((d-t:ℕ):ℝ) := by exact_mod_cast H
    simpa only [Nat.cast_succ,Nat.cast_sub ht.le] using hh
  rw [blockVacancy_coeff (Nat.succ_le_of_lt ht),blockVacancy_coeff ht.le]
  change x*((t:ℝ)+1)^2*(a^2*c*x^(d-(t+1))/Z) =
    ((d:ℝ)-t)*(b^2*((d-t).factorial:ℝ)*x^(d-t)/Z)
  calc
    _ = (a*((t:ℝ)+1))^2*c*x^(d-t)/Z := by rw [hpow]; ring
    _ = (b*((d:ℝ)-t))^2*c*x^(d-t)/Z := by rw [hCh]
    _ = _ := by rw [hfact]; ring

theorem blockVacancy_moment_relations (d : ℕ) (x : ℝ) :
    x*finiteMoment (blockVacancyPGF d x) d 2 =
        (d:ℝ)*finiteMoment (blockVacancyPGF d x) d 0-finiteMoment (blockVacancyPGF d x) d 1 ∧
    x*finiteMoment (blockVacancyPGF d x) d 3 =
        (d:ℝ)*finiteMoment (blockVacancyPGF d x) d 0+((d:ℝ)-1)*finiteMoment (blockVacancyPGF d x) d 1-
          finiteMoment (blockVacancyPGF d x) d 2 := by
  let p (t : ℕ) := (blockVacancyPGF d x).coeff t
  have H₂ : x*(∑ t ∈ Finset.range (d+1), p t*(t:ℝ)^2) =
      ∑ t ∈ Finset.range d, ((d:ℝ)-t)*p t := by
    conv_lhs => rw [Finset.sum_range_succ',Nat.cast_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
      mul_zero,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := blockVacancy_coeff_succ (x := x) (Finset.mem_range.mp ht)
    simpa only [p,Nat.cast_succ,mul_assoc,mul_left_comm,mul_comm] using h
  have H₃ : x*(∑ t ∈ Finset.range (d+1), p t*(t:ℝ)^3) =
      ∑ t ∈ Finset.range d, ((d:ℝ)-t)*p t*((t:ℝ)+1) := by
    conv_lhs => rw [Finset.sum_range_succ',Nat.cast_zero,zero_pow (by norm_num : (3:ℕ) ≠ 0),
      mul_zero,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h : x*((t:ℝ)+1)^2*p (t+1) = ((d:ℝ)-t)*p t :=
      blockVacancy_coeff_succ (x := x) (Finset.mem_range.mp ht)
    rw [Nat.cast_succ,show x*(p (t+1)*((t:ℝ)+1)^3) =
      (x*((t:ℝ)+1)^2*p (t+1))*((t:ℝ)+1) by ring,h]
  have E₂ : (∑ t ∈ Finset.range d, ((d:ℝ)-t)*p t) =
      ∑ t ∈ Finset.range (d+1), ((d:ℝ)-t)*p t := by
    rw [Finset.sum_range_succ,sub_self,zero_mul,add_zero]
  have E₃ : (∑ t ∈ Finset.range d, ((d:ℝ)-t)*p t*((t:ℝ)+1)) =
      ∑ t ∈ Finset.range (d+1), ((d:ℝ)-t)*p t*((t:ℝ)+1) := by
    rw [Finset.sum_range_succ,sub_self,zero_mul,zero_mul,add_zero]
  constructor
  · rw [show finiteMoment (blockVacancyPGF d x) d 2 = ∑ t ∈ Finset.range (d+1), p t*(t:ℝ)^2 from rfl,H₂,E₂]
    simp only [finiteMoment,p,Finset.mul_sum,← Finset.sum_sub_distrib,pow_zero,pow_one,mul_one]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [show finiteMoment (blockVacancyPGF d x) d 3 = ∑ t ∈ Finset.range (d+1), p t*(t:ℝ)^3 from rfl,H₃,E₃]
    simp only [finiteMoment,p,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
      pow_zero,pow_one,mul_one]
    exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms blockVacancyPGF_factors
#print axioms blockVacancy_moment_relations

end KiwiLean.R552
