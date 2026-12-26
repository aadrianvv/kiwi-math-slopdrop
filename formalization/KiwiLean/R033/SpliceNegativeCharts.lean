import KiwiLean.R033.SpliceTwoWords
/-! An actual strictly negative, all-real-line polynomial after replacing
two words. Compact endpoints include x=0 on the reciprocal chart, so this
also enforces strict negativity of the advertised leading coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def oldChart (n:ℕ)(v:ℕ→ℝ)(rev:Bool)(j:ℕ):ℝ:=if rev then v (n-j) else v j
def firstWord (L R:ℕ→ℝ)(rev:Bool):ℕ→ℝ:=if rev then R else L
theorem chart_splice_eval {n H:ℕ}(cut:2*H≤n)(v L R:ℕ→ℝ)(r:Bool)(x:ℝ):
    (kac (n+1) (oldChart n (threePiece n H L R v) r)).eval x=
      (kac (n+1) (threePiece n H (firstWord L R r) (firstWord R L r) (oldChart n v r))).eval x:=by
  cases r
  · rfl
  · simp only [kac_eval]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun q:ℝ=>q*x^j) (threePiece_flip cut (Nat.lt_succ_iff.mp (mem_range.mp hj)) L R v)

theorem negative_large_replacement {n H:ℕ}(hn:Even n)(cut:2*H≤n)(v L R:ℕ→ℝ){x:ℝ}(xz:x≠0)
    (left:(kac H L).eval x≤(kac H v).eval x)
    (right:(kac H R).eval x⁻¹≤(kac H (fun j=>v (n-j))).eval x⁻¹):
    (kac (n+1) (threePiece n H L R v)).eval x≤(kac (n+1) v).eval x:=by
  rw [split_prefix_words cut,split_raw_words cut v,reciprocal_end_exact cut _ xz,reciprocal_end_exact cut _ xz]
  exact add_le_add (add_le_add left le_rfl) (mul_le_mul_of_nonneg_left right (hn.pow_nonneg _))

theorem negative_small_replacement {n H:ℕ}(cut:2*H≤n)(v L R:ℕ→ℝ)(x m:ℝ)
    (lm:(kac H L).eval x≤ -m)(mid:|interiorRead n H v x|<m/2)
    (high:|reflectedEnd n H R x|≤m/2):
    (kac (n+1) (threePiece n H L R v)).eval x<0:=by
  rw [split_prefix_words cut]
  linarith only [lm,(abs_lt.mp mid).2,(abs_le.mp high).2]

theorem negative_both_charts_global {n:ℕ}(hn:Even n)(v:ℕ→ℝ)
    (sg:∀r:Bool,∀x:ℝ,|x|≤1→(kac (n+1) (oldChart n v r)).eval x<0):
    v n<0 ∧ ∀x:ℝ,(kac (n+1) v).eval x<0:=by
  constructor
  · have H:=sg true 0 (by norm_num)
    simpa only [oldChart,ite_true,←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,
      Nat.zero_lt_succ,ite_true,Nat.sub_zero] using H
  · intro x
    by_cases small:|x|≤1
    · exact sg false x small
    · have h : 1 < |x| :=not_le.mp small
      have nz:x≠0:=by intro e;simp only [e,abs_zero] at h;linarith
      have inv:|x⁻¹|≤1:=by rw [abs_inv];exact inv_le_one_of_one_le₀ h.le
      have neg: (printedReverse n v).eval x⁻¹<0:=sg true x⁻¹ inv
      rw [←reverse_eval n v nz]
      exact mul_neg_of_neg_of_pos neg (lt_of_le_of_ne (hn.pow_nonneg _) (Ne.symm (pow_ne_zero _ nz)))

theorem splice_physical_zones {n H:ℕ}(hn:Even n)(cut:2*H≤n)(v L R:ℕ→ℝ){e:ℝ}(ep:0<e)
    (mass:Bool→ℝ→ℝ)
    (low:∀r:Bool,∀x:ℝ,|x|≤e→
      (kac H (firstWord L R r)).eval x≤ -mass r x ∧
      |interiorRead n H (oldChart n v r) x|<mass r x/2 ∧
      |reflectedEnd n H (firstWord R L r) x|≤mass r x/2)
    (high:∀r:Bool,∀x:ℝ,e≤|x|→|x|≤1→
       (kac (n+1) (oldChart n v r)).eval x<0 ∧
       (kac H (firstWord L R r)).eval x≤(kac H (oldChart n v r)).eval x ∧
       (kac H (firstWord R L r)).eval x⁻¹≤(kac H (fun j=>oldChart n v r (n-j))).eval x⁻¹):
    (threePiece n H L R v) n<0 ∧ ∀x:ℝ,(kac (n+1) (threePiece n H L R v)).eval x<0:=by
  apply negative_both_charts_global hn (threePiece n H L R v)
  intro r x xh
  rw [chart_splice_eval cut]
  by_cases b:|x|≤e
  · obtain ⟨l,m,t⟩:=low r x b
    exact negative_small_replacement cut _ _ _ _ _ l m t
  · obtain ⟨n₀,l,t⟩:=high r x (le_of_not_ge b) xh
    have nz:x≠0:=by intro f;rw [f,abs_zero] at b;exact b ep.le
    exact (negative_large_replacement hn cut _ _ _ nz l t).trans_lt n₀

#print axioms splice_physical_zones
end KiwiLean.R033
