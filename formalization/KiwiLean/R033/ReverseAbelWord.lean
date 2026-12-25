import KiwiLean.R033.CutoffAbelPrice
import KiwiLean.R033.FourCharts
import KiwiLean.R033.MaximalPath
/-! Honest cutoff control for a raw word and every reversed partial word.
The bound involves its one signed maximal partial sum; no argument treats
the sign-twisted iid law as symmetric. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem prefix_backwards (v:ℕ→ℝ){m k:ℕ}(mk:m≤k):
    pref (fun j=>v (k-1-j)) m=pref v k-pref v (k-m):=by
  let f:=fun j:ℕ=>v (k-m+j)
  have rev:pref (fun j=>v (k-1-j)) m=∑j∈range m,f j:=by
    rw [←sum_range_reflect f m]
    exact sum_congr rfl (fun i hi=>congrArg v (by have b:=mem_range.mp hi;omega))
  have e:pref v k=pref v (k-m)+(∑j∈range m,f j):=by
    change (∑j∈range k,v j)=_
    conv_lhs=>rw [show k=k-m+m by omega]
    exact sum_range_add v _ _
  rw [rev,e];ring

theorem reverse_prefix_cap (v:ℕ→ℝ){m k:ℕ}(mk:m≤k):|pref (fun j=>v (k-1-j)) m|≤2*runAbs v k:=by
  rw [prefix_backwards v mk]
  exact ((abs_sub _ _).trans (add_le_add (pref_le_runAbs v le_rfl) (pref_le_runAbs v (Nat.sub_le ..)))).trans_eq (by ring)

theorem shifted_reverse_word (v:ℕ→ℝ)(j k L:ℕ){x:ℝ}(x0:0≤x)(x1:x≤1)(cut:x^(2*L)≤1/2):
    |x^j*(kac k (fun i=>v (k-1-i))).eval x|≤8*runAbs v k*evenMass L x/((j:ℝ)+1):=by
  apply (shifted_block_word_price (fun i=>v (k-1-i)) j k L (mul_nonneg (by norm_num) (runAbs_nonneg ..))
    x0 x1 cut (fun m hi=>reverse_prefix_cap v hi)).trans_eq
  ring

theorem bounded_increasing_word (v:ℕ→ℝ){k:ℕ}{x B:ℝ}(x1:1≤x)(cap:x^(k-1)≤B):
    |(kac k v).eval x|≤2*B*runAbs v k:=by
  have x0:0<x:=zero_lt_one.trans_le x1
  cases k with
  | zero=>
    have h:1≤B:=by simpa using cap
    simp [kac,runAbs]
  | succ k=>
    have re:|(printedReverse k v).eval x⁻¹|≤2*runAbs v (k+1):=by
      apply finite_abel_cap (fun j=>v (k-j)) (k+1) (mul_nonneg (by norm_num) (runAbs_nonneg ..)) (inv_nonneg.mpr x0.le)
        (inv_le_one_of_one_le₀ x1)
      intro m hm
      exact reverse_prefix_cap v hm
    rw [←reverse_eval k v x0.ne',abs_mul,abs_pow,abs_of_nonneg x0.le]
    exact ((mul_le_mul re cap (pow_nonneg x0.le _) (mul_nonneg (by norm_num) (runAbs_nonneg ..)))).trans_eq (by ring)
#print axioms prefix_backwards
#print axioms shifted_reverse_word
#print axioms bounded_increasing_word
end KiwiLean.R033
