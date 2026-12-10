import KiwiLean.Wave3_7Pivot
import KiwiLean.Wave3_7Residues

/-! The strict simplex removed at a smooth lattice corner and its
penultimate coefficient after positive integer phase matching. -/
namespace KiwiLean.Wave3_7
open Finset Nat Polynomial
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- The nonnegative lattice points strictly below the cut plane. -/
abbrev StrictCut (d p k : ℕ) :=
  {x : Fin d → ℕ // p * (∑ i, x i) < k}

/-- The natural ceiling of k/p for p positive. -/
def cutCeil (p k : ℕ) : ℕ := k/p + if k%p=0 then 0 else 1

private theorem lt_cutCeil (p k t : ℕ) (hp : 0 < p) :
    t < cutCeil p k ↔ p*t < k := by
  have hdiv := Nat.mod_add_div k p
  have hr := Nat.mod_lt k hp
  have ht : t < k/p → p*t < p*(k/p) := fun h => Nat.mul_lt_mul_of_pos_left h hp
  have hf : ¬ t < k/p → p*(k/p) ≤ p*t := fun h => Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)
  by_cases h : k%p=0
  · simp only [cutCeil,h,ite_true,Nat.add_zero] at *
    omega
  · simp only [cutCeil,h,ite_false]
    constructor
    · intro h'
      have hi := Nat.mul_le_mul_left p (show t ≤ k/p by omega)
      omega
    · intro h'
      by_contra hn
      have hi := Nat.mul_le_mul_left p (show k/p+1 ≤ t by omega)
      rw [Nat.mul_add,Nat.mul_one] at hi
      omega

/-- Exact strict cut count, including the empty cut at dilation zero. -/
theorem strict_cut_count (d p k : ℕ) (hd : 0<d) (hp : 0<p) :
    Nat.card (StrictCut d p k) = (cutCeil p k + d - 1).choose d := by
  have hc : 0 < cutCeil p k ↔ 0 < k := by simpa using lt_cutCeil p k 0 hp
  by_cases hk : k=0
  · subst k
    have hc0 : cutCeil p 0 = 0 := by omega
    let : IsEmpty (StrictCut d p 0) := ⟨fun x => (Nat.not_lt_zero _) x.property⟩
    rw [Nat.card_of_isEmpty,hc0,Nat.zero_add,Nat.choose_eq_zero_of_lt (by omega)]
  · have hc' := hc.mpr (Nat.pos_of_ne_zero hk)
    let e : StrictCut d p k ≃ Simplex d (cutCeil p k-1) :=
      Equiv.subtypeEquivRight fun x => (lt_cutCeil p k _ hp).symm.trans (by omega)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,simplex_count]
    congr 1
    omega

/-- The fractional difference between k/p and its ceiling. -/
def cutResidue (u : ℚ) : ℚ := if u=0 then 0 else 1-u

private theorem cutCeil_cast (p k : ℕ) (hp : 0<p) :
    (cutCeil p k : ℚ) = (k:ℚ)/(p:ℚ)+cutResidue ((k%p:ℕ)/(p:ℚ)) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div k p)
  push_cast at h
  have hk : (k:ℚ)/(p:ℚ) = (k/p:ℕ) + (k%p:ℕ)/(p:ℚ) := by
    field_simp
    linarith
  rw [hk]
  by_cases hr : k%p=0
  · simp [cutCeil,cutResidue,hr]
  · have hr' : ((k%p:ℕ):ℚ)/(p:ℚ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hr) hp0
    simp only [cutCeil,cutResidue,hr,hr',ite_false,Nat.cast_add,Nat.cast_one]
    ring

/-- In dimension d+1, the residue-wise strict-cut polynomial. -/
def cutPolynomial (d p : ℕ) (u : ℚ) : ℚ[X] :=
  (preHilbertPoly ℚ (d+1) 1).comp (C ((p:ℚ)⁻¹)*X+C (cutResidue u))

theorem strict_cut_eval (d p k : ℕ) (hp : 0<p) :
    (Nat.card (StrictCut (d+1) p k) : ℚ) =
      (cutPolynomial d p ((k%p:ℕ)/(p:ℚ))).eval (k:ℚ) := by
  rw [cutPolynomial,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,mul_comm,
    ← div_eq_mul_inv,← cutCeil_cast p k hp,
    preHilbertPoly_eq_choose_add_sub ℚ (d+1) (by omega), strict_cut_count _ _ _ (by omega) hp]

private theorem affine_coeff (P : ℚ[X]) (a v : ℚ) (j : ℕ) :
    (P.comp (C a * X + C v)).coeff j =
      (∑ t ∈ range (P.natDegree+1), P.coeff t * (t.choose j:ℚ)*v^(t-j))*a^j := by
  have h : (X + C v : ℚ[X]).comp (C a * X) = C a * X + C v := by simp
  rw [← h,← comp_assoc,comp_C_mul_X_coeff]
  congr 1
  simp only [comp,eval₂_eq_sum_range,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  apply sum_congr rfl
  intro t _
  ring

/-- The penultimate coefficient of the strict cut differs from a constant
by the ceiling residue multiplied by a strictly positive rational. -/
theorem cut_penultimate (d p : ℕ) (u : ℚ) :
    (cutPolynomial d p u).coeff d =
      ((preHilbertPoly ℚ (d+1) 1).coeff d + cutResidue u/(d ! : ℚ))*((p:ℚ)⁻¹)^d := by
  rw [cutPolynomial,affine_coeff,natDegree_preHilbertPoly,sum_range_succ]
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_preHilbertPoly_self,Nat.choose_succ_self_right,Nat.factorial_succ]
    simp only [Nat.choose_self,Nat.sub_self,Nat.cast_one,pow_zero,mul_one,Nat.cast_mul,
      Nat.cast_add,Nat.add_sub_cancel_left,pow_one]
    congr 1
    have hn : (d+1:ℚ) ≠ 0 := by positivity
    field_simp
  · intro j hj h
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; omega),Nat.cast_zero,mul_zero,zero_mul]

/-- Every coefficient above the penultimate degree is independent of the residue. -/
theorem cut_above_penultimate (d p j : ℕ) (hj : d<j) (u : ℚ) :
    (cutPolynomial d p u).coeff j = (cutPolynomial d p 0).coeff j := by
  simp only [cutPolynomial,affine_coeff,natDegree_preHilbertPoly]
  congr 1
  apply sum_congr rfl
  intro t ht
  by_cases h : t<j
  · simp [Nat.choose_eq_zero_of_lt h]
  · have h' : t=j := by have := mem_range.mp ht; omega
    simp [h']

private theorem sum_nat_rat (q : ℕ) :
    (∑ r ∈ range q, (r:ℚ)) = q*(q-1:ℚ)/2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- The cut average at order q is exactly (q-1)/(2q). -/
theorem gridMean_cutResidue (q : ℕ) (hq : 0<q) :
    gridMean q cutResidue = (1:ℚ)/2-(q:ℚ)⁻¹/2 := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h (r : ℕ) :
      cutResidue ((r:ℚ)/q) = 1-(r:ℚ)/q - if r=0 then 1 else 0 := by
    by_cases hr : r=0
    · subst r
      simp [cutResidue]
    · have hnr : (r:ℚ)/q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hr) hq0
      simp [cutResidue,hr,hnr]
  unfold gridMean
  simp_rw [h]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_nat_rat,sum_ite_eq',ite_eq_left (mem_range.mpr hq)]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp
  ring

#print axioms strict_cut_count
#print axioms strict_cut_eval
#print axioms cut_penultimate
#print axioms cut_above_penultimate
#print axioms gridMean_cutResidue
/-- The cut residue has the negative top divisor pivot from the source formula. -/
theorem gridPivot_cutResidue (p : ℕ) (hp : 2 ≤ p) :
    gridPivot p cutResidue = (-1/2:ℚ)*∏ s ∈ p.primeFactors, (1-(s:ℚ)⁻¹) := by
  have he (q : ℕ) (hq : 0<q) :
      gridMean q cutResidue = (1:ℚ)/2+gridMean q (Polynomial.bernoulli 1).eval := by
    rw [gridMean_cutResidue q hq]
    have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold gridMean
    simp only [Polynomial.bernoulli_one,eval_sub,eval_X,eval_C,sum_sub_distrib,
      ← sum_div,sum_const,card_range,nsmul_eq_mul,sum_nat_rat]
    field_simp
    ring
  have hz : (∑ q ∈ p.divisors, (μ q:ℚ)) = 0 := by
    change (∑ q ∈ p.divisors, (μ : ArithmeticFunction ℚ) q) = 0
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.coe_moebius_mul_coe_zeta]
    exact ArithmeticFunction.one_apply_ne (by omega)
  calc
    gridPivot p cutResidue =
        (∑ q ∈ p.divisors, (μ q:ℚ) * ((1:ℚ)/2+gridMean q (Polynomial.bernoulli 1).eval)) := by
      exact sum_congr rfl fun q hq => congrArg (fun x => (μ q:ℚ)*x) (he q (pos_of_mem_divisors hq))
    _ = gridPivot p (Polynomial.bernoulli 1).eval := by
      simp only [mul_add,sum_add_distrib,← sum_mul,hz,zero_mul,zero_add,gridPivot]
    _ = _ := by rw [gridPivot_bernoulli p 1 (by omega),_root_.bernoulli_one]; simp

private theorem cut_degree_le (d p : ℕ) (u : ℚ) :
    (cutPolynomial d p u).natDegree ≤ d+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [cutPolynomial,affine_coeff,natDegree_preHilbertPoly]
  have h : ∑ t ∈ range (d+1+1),
      (preHilbertPoly ℚ (d+1) 1).coeff t * (t.choose j:ℚ) * cutResidue u^(t-j) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have ht' : t<j := by have := mem_range.mp ht; omega
    simp [Nat.choose_eq_zero_of_lt ht']
  rw [h,zero_mul]

private theorem gridMean_affine (q : ℕ) (hq : 0<q) (a b : ℚ) (f : ℚ → ℚ) :
    gridMean q (fun x => a + b*f x) = a + b*gridMean q f := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold gridMean
  rw [sum_add_distrib,← mul_sum]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp

private theorem gridMean_const (q : ℕ) (hq : 0<q) (a : ℚ) :
    gridMean q (fun _ => a) = a := by
  simpa only [zero_mul,add_zero] using gridMean_affine q hq a 0 cutResidue

private theorem gcd_order_pos {p : ℕ} (hp : 0<p) (k : ℕ) : 0 < p/(k.gcd p) := by
  have hd : k.gcd p * (p/(k.gcd p)) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,Nat.mul_zero] at hd
  exact hp.ne' hd.symm

private theorem gridMean_cut_order_zero {p : ℕ} (hp : 0<p) (k : ℕ) :
    gridMean (p/(k.gcd p)) cutResidue = 0 ↔ p ∣ k := by
  let q := p/(k.gcd p)
  have hq : 0<q := gcd_order_pos hp k
  rw [gridMean_cutResidue _ hq]
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro h
    have hr : (q:ℚ) = 1 := by
      change 1/2-(q:ℚ)⁻¹/2 = 0 at h
      field_simp at h
      linarith
    have hn : q = 1 := by exact_mod_cast hr
    have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_right k p)
    change k.gcd p * q = p at hd
    rw [hn,Nat.mul_one] at hd
    rw [← hd]
    exact Nat.gcd_dvd_left k p
  · intro h
    dsimp only [q]
    rw [Nat.gcd_eq_right h,Nat.div_self hp]
    norm_num

private theorem sum_cut_comm (M : List ℕ) (N : ℕ) (f : ℕ → ℕ → ℚ) :
    (M.map fun m => ∑ j ∈ range N, f m j).sum =
      ∑ j ∈ range N, (M.map fun m => f m j).sum := by
  induction M with
  | nil => simp
  | cons m M ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

/-- A positive package of actual corner cuts whose coefficients are
gcd-invariant, and whose penultimate coefficient has exactly the positive
periods divisible by p. -/
theorem balanced_cut_count (d p : ℕ) [NeZero p] :
    ∃ (M : List ℕ) (H : ℕ → ℕ → ℚ) (lead : ℚ),
      (∀ m ∈ M, 0<m) ∧
      (∀ k, (M.map fun m => (Nat.card (StrictCut (d+1) p (m*k)) : ℚ)).sum =
        lead*(k:ℚ)^(d+1) + ∑ j ∈ range (d+1), (k:ℚ)^j*H j (k.gcd p)) ∧
      ∀ T, (∀ k, H d ((k+T).gcd p)=H d (k.gcd p)) ↔ p ∣ T := by
  have hp := NeZero.pos p
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨M,A,hM,hA,hbal⟩ := balanced_dilations p (d+1)
  let H (j g : ℕ) := A j*p*gridMean (p/g) (fun u => (cutPolynomial d p u).coeff j)
  let L := A (d+1)*p*(cutPolynomial d p 0).coeff (d+1)
  refine ⟨M,H,L,hM,?_,?_⟩
  · intro k
    have hm (m : ℕ) : (Nat.card (StrictCut (d+1) p (m*k)) : ℚ) =
      ∑ j ∈ range (d+2), (k:ℚ)^j*((m:ℚ)^j *
        (cutPolynomial d p (((m*k)%p:ℕ)/(p:ℚ))).coeff j) := by
      rw [strict_cut_eval _ _ _ hp,eval_eq_sum_range' (n := d+2) ((cut_degree_le d p _).trans_lt (Nat.lt_succ_self _))]
      apply sum_congr rfl
      intro j _
      rw [Nat.cast_mul,mul_pow]
      ring
    simp_rw [hm]
    rw [sum_cut_comm]
    have coeff_sum (j : ℕ) (hj : j ≤ d+1) :
      (M.map fun m : ℕ => (k:ℚ)^j*((m:ℚ)^j *
        (cutPolynomial d p (((m*k)%p:ℕ)/(p:ℚ))).coeff j)).sum =
        (k:ℚ)^j * H j (k.gcd p) := by
      rw [List.sum_map_mul_left]
      congr 1
      let f (u : ℚ) := (cutPolynomial d p u).coeff j
      have hb := hbal j hj (fun r => f ((((r*k).val:ℕ):ℚ)/p))
      simp only [← Nat.cast_mul,ZMod.val_natCast] at hb
      rw [hb]
      have h := average_mul_residues p k f
      unfold H gridMean
      change A j * (∑ r : ZMod p, f ((((r*k).val:ℕ):ℚ)/p)) =
        A j * p * ((∑ r ∈ range (p/k.gcd p), f ((r:ℚ)/(p/k.gcd p:ℕ)))/(p/k.gcd p:ℕ))
      rw [(div_eq_iff hp0).mp h]
      ring
    calc
      _ = ∑ j ∈ range (d+2), (k:ℚ)^j * H j (k.gcd p) :=
        sum_congr rfl fun j hj => coeff_sum j (by have := mem_range.mp hj; omega)
      _ = _ := by
        rw [sum_range_succ,add_comm]
        unfold H L
        simp_rw [cut_above_penultimate d p (d+1) (by omega)]
        rw [gridMean_const _ (gcd_order_pos hp k)]
        ring
  · intro T
    constructor
    · intro h
      have ht := h 0
      simp only [Nat.zero_add,Nat.gcd_zero_left] at ht
      dsimp only [H] at ht
      have hA0 : A d*(p:ℚ) ≠ 0 := mul_ne_zero (hA d).ne' hp0
      have hh := (mul_right_inj' hA0).mp ht
      have eqn (g : ℕ) (hg : 0 < p/g) :
          gridMean (p/g) (fun u => (cutPolynomial d p u).coeff d) =
            (preHilbertPoly ℚ (d+1) 1).coeff d*((p:ℚ)⁻¹)^d +
              (((p:ℚ)⁻¹)^d/(d ! : ℚ))*gridMean (p/g) cutResidue := by
        let a := (preHilbertPoly ℚ (d+1) 1).coeff d*((p:ℚ)⁻¹)^d
        let b := ((p:ℚ)⁻¹)^d/(d ! : ℚ)
        trans gridMean (p/g) (fun u => a + b*cutResidue u)
        · apply congrArg (gridMean (p/g))
          funext u
          rw [cut_penultimate]
          dsimp only [a,b]
          ring
        · exact gridMean_affine _ hg a b cutResidue
      rw [eqn _ (gcd_order_pos hp T),eqn p (by rw [Nat.div_self hp]; omega)] at hh
      have hpc : ((p:ℚ)⁻¹)^d/(d ! : ℚ) ≠ 0 := by positivity
      have he := (mul_right_inj' hpc).mp (add_left_cancel hh)
      rw [show p/p=1 from Nat.div_self hp,gridMean_cutResidue 1 (by decide)] at he
      apply (gridMean_cut_order_zero hp T).mp
      norm_num at he
      exact he
    · rintro ⟨s,rfl⟩ k
      simp

#print axioms gridPivot_cutResidue
#print axioms balanced_cut_count
end
end KiwiLean.Wave3_7
