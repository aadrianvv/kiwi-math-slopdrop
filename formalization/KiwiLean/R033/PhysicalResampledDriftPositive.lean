import KiwiLean.R033.PhysicalResampledDriftSubtract
import KiwiLean.R033.ReversePiece
/-! Genuine deterministic fresh-prefix implication on the entire
positive-argument near-edge interval. The available auxiliary drift
estimate pays the original centered polynomial, and old prefix maxima
pay the only two initial pieces removed from it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem drifts_split {n H:ℕ}(cut:2*H≤n)(u:ℕ→ℝ)(x:ℝ):
    (kac (n+1) u).eval x=(kac H u).eval x+
      (∑j∈Finset.Icc H (n-H),u j*x^j)+∑j∈range H,u (n-j)*x^(n-j):=by
  have K:=three_piece_sum n H cut u (fun j=>u (n-j)) u (fun j=>x^j)
  have E:(∑j∈range (n+1),x^j*threePiece n H u (fun j=>u (n-j)) u j)=
    ∑j∈range (n+1),x^j*u j:=by
    apply sum_congr rfl
    intro j hj
    have jn:j≤n:=by have :=mem_range.mp hj;omega
    simp [threePiece,Nat.sub_sub_self jn]
  rw [E] at K
  simpa only [kac_eval,mul_comm] using K

theorem fresh_reflected_nonneg {n H:ℕ}(cut:2*H≤n)(v:ℕ→ℝ){x:ℝ}(x0:0<x)
    (fresh:0≤(kac H v).eval x⁻¹):
    0≤∑j∈range H,v j*x^(n-j):=by
  have E:(∑j∈range H,v j*x^(n-j))=x^n*(kac H v).eval x⁻¹:=by
    rw [kac_eval,mul_sum]
    apply sum_congr rfl
    intro j hj
    have jn:j≤n:=by have :=mem_range.mp hj;omega
    have s:n=n-j+j:=(Nat.sub_add_cancel jn).symm
    have p:x^n*(x⁻¹)^j=x^(n-j):=by
      calc _=(x^(n-j)*x^j)*(x^j)⁻¹:=by conv_lhs=>rw [s,pow_add,inv_pow]
           _=_:=by field_simp [pow_ne_zero _ x0.ne']
    calc _=v j*(x^n*(x⁻¹)^j):=by rw [p]
         _=_:=by ring
  rw [E];exact mul_nonneg (pow_nonneg x0.le _) fresh

theorem spliced_whole_positive_drift {n L:ℕ}(cut:4*L≤n)(lp:0<L)
    (a r u:ℕ→ℝ){μ κ b x:ℝ}(mp:0<μ)(kp:0<κ)(bp:0<b)(bc:2*b≤min (κ/4) μ)
    (lo:exp (-1/((2*L:ℕ):ℝ))≤x)(x1:x≤1)
    (left:κ*evenMass L x≤(kac (2*L) a).eval x)
    (right:0≤(kac (2*L) r).eval x⁻¹)
    (aux:0<(kac (n+1) (fun j=>b+u j)).eval x)
    (cap:runAbs u (2*L)+2*runAbs (fun j=>u (n-j)) (2*L)≤b*(((2*L:ℕ):ℝ)/3)):
    0<(kac (n+1) (threePiece n (2*L) a r (fun j=>μ+u j))).eval x:=by
  let H:=2*L
  have H0:0<H:=by dsimp only [H];omega
  have hc:2*H≤n:=by dsimp only [H];omega
  have x0:0<x:=(exp_pos _).trans_le lo
  let S:=∑j∈range (n+1),x^j
  let O:=(kac H u).eval x
  let T:=∑j∈range H,u (n-j)*x^(n-j)
  let C:=(kac (n+1) u).eval x
  let F:= (kac H a).eval x+μ*(∑j∈Finset.Icc H (n-H),x^j)+∑j∈range H,r j*x^(n-j)
  have m:(H:ℝ)/3≤S:=geometric_mass_large H0 (by omega) lo x1
  have sp:0<S:=by
    have hz:0<(H:ℝ):=by exact_mod_cast H0
    linarith
  have A:0<C+b*S:=by
    simpa only [kac_eval,add_mul,sum_add_distrib,←Finset.mul_sum,S,C,add_comm] using aux
  have cap':|O|+|T|≤b*S:=(subtract_centered_end_caps hc u x0.le x1).trans
    (cap.trans (mul_le_mul_of_nonneg_left m bp.le))
  have mass:=fresh_positive_drift_mass n L cut a r mp kp x0 x1 left (fresh_reflected_nonneg hc r x0 right)
  have split:=drifts_split hc (fun _=>1) x
  simp only [kac_eval,one_mul] at split
  have Q:min (κ/4) μ*S≤F:=by
    dsimp only [S,F,H]
    rw [split] at ⊢
    exact mass
  have pos:=fresh_positive_after_auxiliary_drift bp bc sp A cap' Q
  have R:=three_piece_sum n H hc a r (fun j=>μ+u j) (fun j=>x^j)
  have E:(kac (n+1) (threePiece n H a r (fun j=>μ+u j))).eval x=
      F+(∑j∈Finset.Icc H (n-H),u j*x^j):=by
    simp only [kac_eval,mul_comm] at R ⊢
    rw [R]
    dsimp only [F]
    simp only [kac_eval,add_mul,sum_add_distrib,←Finset.mul_sum]
    ring
  rw [E]
  have Csplit:=drifts_split hc u x
  change C=O+(∑j∈Finset.Icc H (n-H),u j*x^j)+T at Csplit
  linarith only [pos,Csplit]

#print axioms spliced_whole_positive_drift
end KiwiLean.R033
