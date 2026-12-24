import KiwiLean.R033.AdaptiveSmallEnd
/-! In a fixed compact subinterval inside the unit disc, spacing the
even powers makes the first differing bounded coefficient dominate every
later choice. This strengthens the ordinary Sperner near-contact bound
to an exponential one; no atomlessness assumption is involved. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem geometric_after (n k:ℕ) (r:ℝ):
    (1-r)*(∑j∈range n,if k<j then r^j else 0) = (if k<n then r^(k+1)-r^n else 0):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,mul_add,ih]
    by_cases h:k<n
    · simp only [ite_eq_left h,ite_eq_left (Nat.lt_succ_of_lt h),pow_succ];ring
    · rcases eq_or_lt_of_le (le_of_not_gt h) with e|e
      · subst n;simp
      · simp only [ite_eq_right h,ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt e)),mul_zero,add_zero]

theorem lacunary_tail {N:ℕ} (k:Fin N) {r:ℝ} (hr:0≤r):
    (1-r)*(∑j:Fin N,if k<j then r^j.val else 0) ≤ r^k.val*r:=by
  change (1-r)*(∑j:Fin N,if k.val<j.val then r^j.val else 0)≤_
  rw [Fin.sum_univ_eq_sum_range (fun j=>if k.val<j then r^j else 0) N,geometric_after,ite_eq_left k.isLt,pow_succ]
  linarith only [pow_nonneg hr N]

theorem lacunary_first_gap {N:ℕ} (k:Fin N) (v w:Fin N→ℝ) {a B r:ℝ}
    (ar:0≤r) (r1:r<1) (_a0:0≤a) (B0:0≤B) (small:2*B*r≤a*(1-r))
    (before:∀j<k,w j=v j) (lead:a≤w k-v k) (diam:∀j, |w j-v j|≤B):
    (a/2)*r^k.val ≤ (∑j:Fin N,w j*r^j.val)-(∑j:Fin N,v j*r^j.val):=by
  classical
  let T:=∑j:Fin N,if k<j then r^j.val else 0
  have loss:B*T≤(a/2)*r^k.val:=by
    have H:=mul_le_mul_of_nonneg_left (lacunary_tail k ar) B0
    have J:=mul_le_mul_of_nonneg_right small (pow_nonneg ar k.val)
    have hpos:0<1-r:=sub_pos.mpr r1
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    dsimp only [T] at *
    nlinarith only [H,J]
  have term(j:Fin N):
      (if j=k then a*r^k.val else 0)-B*(if k<j then r^j.val else 0) ≤ w j*r^j.val-v j*r^j.val:=by
    rcases lt_trichotomy j k with f|eq|h
    · simp [f.ne,not_lt.mpr f.le,before j f]
    · subst j;simp only [lt_self_iff_false,ite_false,mul_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_right lead (pow_nonneg ar _)).trans_eq (sub_mul ..)
    · rw [ite_eq_right (ne_of_gt h),ite_eq_left h,zero_sub]
      have p:=mul_le_mul_of_nonneg_right (abs_le.mp (diam j)).1 (pow_nonneg ar j.val)
      linarith only [p]
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>term j)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum] at H
  change a*r^k.val-B*T≤_ at H
  linarith only [H,loss]
#print axioms lacunary_first_gap
end KiwiLean.R033
