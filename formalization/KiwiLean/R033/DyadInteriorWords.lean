import KiwiLean.R033.ReverseAbelWord
import KiwiLean.R033.DyadWordCut
import KiwiLean.R033.DyadCutInterval
import KiwiLean.R033.ThreePieceRead
/-! Exact signed forward and printed-reverse powers of a cropped dyadic
row of the actual finite coefficient word. The reverse cutoff is at its
true last coefficient, not at the next dyadic endpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def cutRow (s:ℝ)(v:ℕ→ℝ)(i j:ℕ):ℝ:=s^j*v (firstDyadSite i+j)
def cutRun (s:ℝ)(v:ℕ→ℝ)(i:ℕ):ℝ:=runAbs (cutRow s v i) (2^i*2)

theorem cropped_direct_word (s x:ℝ)(sg:s^2=1)(v:ℕ→ℝ)(i k:ℕ):
    (∑j∈range k,v (firstDyadSite i+j)*(s*x)^(firstDyadSite i+j))=
       x^(firstDyadSite i)*(kac k (cutRow s v i)).eval x:=by
  rw [kac_eval,mul_sum]
  apply sum_congr rfl;intro j _
  rw [mul_pow,first_dyad_pow sg,pow_add]
  unfold cutRow;ring

theorem cropped_reflected_word {n:ℕ}(hn:Even n)(s x:ℝ)(sg:s^2=1)(v:ℕ→ℝ)(i k:ℕ)
    (len:firstDyadSite i+k≤n+1):
    (∑j∈range k,v (firstDyadSite i+j)*(s*x)^(n-(firstDyadSite i+j)))=
       x^(n-(firstDyadSite i+k-1))*(kac k (fun j=>cutRow s v i (k-1-j))).eval x:=by
  let f:=fun j:ℕ=>v (firstDyadSite i+j)*(s*x)^(n-(firstDyadSite i+j))
  change (∑j∈range k,f j)=_
  rw [←sum_range_reflect f k,kac_eval,mul_sum]
  apply sum_congr rfl;intro j hj
  have b:=mem_range.mp hj
  have d:firstDyadSite i+(k-1-j)≤n:=by omega
  have e:n-(firstDyadSite i+(k-1-j))=(n-(firstDyadSite i+k-1))+j:=by omega
  dsimp only [f,cutRow];rw [mul_pow,even_reverse_power hn d sg,first_dyad_pow sg,e,pow_add]
  ring

theorem cropped_own_cost (s:ℝ)(sg:s^2=1)(v:ℕ→ℝ)(i k L:ℕ)
    (kc:k≤2^i*2){x:ℝ}(x0:0≤x)(x1:x≤1)(cut:x^(2*L)≤1/2):
    |∑j∈range k,v (firstDyadSite i+j)*(s*x)^(firstDyadSite i+j)|≤
       4*cutRun s v i*evenMass L x/(2:ℝ)^i:=by
  rw [cropped_direct_word s x sg]
  have z:(2:ℝ)^i≤(firstDyadSite i:ℝ)+1:=by
    have e:=dyad_start_offset i
    have p:0<(2:ℕ)^i:=by positivity
    exact_mod_cast (show (2:ℕ)^i≤firstDyadSite i+1 by omega)
  have ep:0≤evenMass L x:=sum_nonneg (fun _ _=>pow_nonneg (sq_nonneg x) _)
  have r:0≤cutRun s v i:=runAbs_nonneg ..
  exact (shifted_block_word_price (cutRow s v i) (firstDyadSite i) k L r x0 x1 cut
    (fun m le=>pref_le_runAbs _ (le.trans kc))).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) z)

theorem cropped_opposite_cost {n h:ℕ}(hn:Even n)(cutoff:2*h≤n)(s:ℝ)(sg:s^2=1)
    (v:ℕ→ℝ)(i k L:ℕ)(kc:k≤2^i*2)(len:firstDyadSite i+k≤h)
    {x:ℝ}(x0:0≤x)(x1:x≤1)(cut:x^(2*L)≤1/2):
    |∑j∈range k,v (firstDyadSite i+j)*(s*x)^(n-(firstDyadSite i+j))|≤
       16*cutRun s v i*evenMass L x/(2:ℝ)^(prefixCover h):=by
  rw [cropped_reflected_word hn s x sg v i k (by omega)]
  let j:=n-(firstDyadSite i+k-1)
  have z:(2:ℝ)^prefixCover h≤2*((j:ℝ)+1):=by
    apply (prefixCover_size h).trans
    have hj:h≤j:=by dsimp only [j];omega
    exact_mod_cast (show h+2≤2*(j+1) by omega)
  have ep:0≤evenMass L x:=sum_nonneg (fun _ _=>pow_nonneg (sq_nonneg x) _)
  have r:0≤cutRun s v i:=runAbs_nonneg ..
  have rk:runAbs (cutRow s v i) k≤cutRun s v i:=
    run_le_of_every_prefix _ k r (fun m le=>pref_le_runAbs _ (le.trans kc))
  have p:=shifted_reverse_word (cutRow s v i) j k L x0 x1 cut
  apply p.trans
  calc _ ≤ 8*cutRun s v i*evenMass L x/((j:ℝ)+1):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left rk (by norm_num)) ep) (by positivity)
       _ = (16*cutRun s v i*evenMass L x)/(2*((j:ℝ)+1)):=by
          apply (div_eq_div_iff (by positivity) (by positivity)).2
          ring
       _ ≤ _ :=div_le_div_of_nonneg_left (by positivity) (by positivity) z

#print axioms cropped_own_cost
#print axioms cropped_opposite_cost
end KiwiLean.R033
