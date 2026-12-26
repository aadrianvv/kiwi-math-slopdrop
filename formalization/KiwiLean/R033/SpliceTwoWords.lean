import KiwiLean.R033.ReversePiece
import KiwiLean.R033.FourCharts
/-! Points near either unit boundary: replacing a pair of finite words
improves the entire polynomial provided it improves exactly the two
physical word reads. This is purely deterministic and retains the
printed high-degree tail, even when its leading coefficient vanishes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def interiorRead (n H:ℕ)(v:ℕ→ℝ)(x:ℝ):ℝ:=∑j∈Finset.Icc H (n-H),v j*x^j
def reflectedEnd (n H:ℕ)(v:ℕ→ℝ)(x:ℝ):ℝ:=∑j∈range H,v j*x^(n-j)

theorem split_prefix_words {n H:ℕ}(cut:2*H≤n)(L R M:ℕ→ℝ)(x:ℝ):
    (kac (n+1) (threePiece n H L R M)).eval x=
      (kac H L).eval x+interiorRead n H M x+reflectedEnd n H R x:=by
  simp only [kac_eval,interiorRead,reflectedEnd]
  simpa only [mul_comm] using three_piece_sum n H cut L R M (fun j=>x^j)

theorem cutoff_raw_identity {n H:ℕ}(v:ℕ→ℝ)(j:ℕ)(jn:j≤n):
    threePiece n H v (fun k=>v (n-k)) v j=v j:=by
  simp only [threePiece,Nat.sub_sub_self jn,ite_self]

theorem split_raw_words {n H:ℕ}(cut:2*H≤n)(v:ℕ→ℝ)(x:ℝ):
    (kac (n+1) v).eval x=
      (kac H v).eval x+interiorRead n H v x+reflectedEnd n H (fun j=>v (n-j)) x:=by
  rw [←split_prefix_words cut]
  simp only [kac_eval]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cutoff_raw_identity v j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

theorem reciprocal_end_exact {n H:ℕ}(cut:2*H≤n)(v:ℕ→ℝ){x:ℝ}(xz:x≠0):
    reflectedEnd n H v x=x^n*(kac H v).eval x⁻¹:=by
  rw [reflectedEnd,kac_eval,mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:j≤n:=by have b:=mem_range.mp hj;omega
  have s:n=n-j+j:=(Nat.sub_add_cancel jn).symm
  have pow:x^n*(x⁻¹)^j=x^(n-j):=by
    calc _ = (x^(n-j)*x^j)*(x^j)⁻¹:=by conv_lhs=>rw [s,pow_add,inv_pow]
         _ = _ :=by field_simp [pow_ne_zero j xz]
  calc _ = v j*(x^n*(x⁻¹)^j):=by rw [pow]
       _ = _ :=by ring

theorem large_prefix_replacement {n H:ℕ}(hn:Even n)(cut:2*H≤n)(v L R:ℕ→ℝ){x:ℝ}(xz:x≠0)
    (left:(kac H v).eval x≤(kac H L).eval x)
    (right:(kac H (fun j=>v (n-j))).eval x⁻¹≤(kac H R).eval x⁻¹):
    (kac (n+1) v).eval x≤(kac (n+1) (threePiece n H L R v)).eval x:=by
  rw [split_raw_words cut v,split_prefix_words cut,reciprocal_end_exact cut _ xz,reciprocal_end_exact cut _ xz]
  exact add_le_add (add_le_add left (le_refl _)) (mul_le_mul_of_nonneg_left right (hn.pow_nonneg _))

theorem small_prefix_replacement {n H:ℕ}(cut:2*H≤n)(v L R:ℕ→ℝ)(x m:ℝ)
    (lm:m≤(kac H L).eval x)(mid:|interiorRead n H v x|<m/2)
    (high:|reflectedEnd n H R x|≤m/2):
    0<(kac (n+1) (threePiece n H L R v)).eval x:=by
  rw [split_prefix_words cut]
  linarith only [lm,(abs_lt.mp mid).1,(abs_le.mp high).1]

theorem reflected_end_bound {n H:ℕ}(cut:2*H≤n)(v:ℕ→ℝ){x c B:ℝ}
    (cx:|x|≤c)(cc:c≤1)(B0:0≤B)(vb:∀j,j<H→|v j|≤B):
    |reflectedEnd n H v x|≤(H:ℝ)*B*c^(n-H):=by
  have c0:0≤c:=(abs_nonneg _).trans cx
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc (∑j∈range H,|v j*x^(n-j)|)≤∑_j∈range H,B*c^(n-H):=by
          apply Finset.sum_le_sum
          intro j hj
          have jh:=mem_range.mp hj
          rw [abs_mul,abs_pow]
          exact mul_le_mul (vb j jh) ((pow_le_pow_left₀ (abs_nonneg x) cx _).trans
            (pow_le_pow_of_le_one c0 cc (show n-H≤n-j by omega))) (pow_nonneg (abs_nonneg _) _) B0
       _ = _ :=by simp [mul_assoc]
#print axioms large_prefix_replacement
#print axioms small_prefix_replacement
#print axioms reflected_end_bound
end KiwiLean.R033
