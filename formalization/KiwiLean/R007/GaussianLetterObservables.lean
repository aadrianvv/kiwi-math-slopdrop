import KiwiLean.R007.PhysicalGroupHighMoments
import KiwiLean.R007.WeightedPrefix
/-! Exact Gaussian marginal of every signed linear functional of the
unit-cell array. Bounds for the simultaneous min-kernel curve use its
increments as a function of the *test index*, not a union bound over
test indices nor an unproved high-order path maximal theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033 KiwiLean.R007.BlockApprox
open scoped ENNReal MeasureTheory ProbabilityTheory

def linearCellTotal {d:ℕ}(w:ℕ→ℝ)(x:Fin d→ℝ):ℝ:=∑i,w i.val*x i
def squarePrice (w:ℕ→ℝ) (i:ℕ):NNReal:=⟨w i^2,sq_nonneg _⟩
theorem linear_unit_cells (d:ℕ) (w:ℕ→ℝ):
    HasLaw (linearCellTotal w) (gaussianReal 0 (∑j∈range d,squarePrice w j)) (normalCells (fun _=>1) d):=by
  let G:=fun _:Fin d=>gaussianReal 0 1
  let X:=fun (j:Fin d)=>(Function.eval j:(Fin d→ℝ)→ℝ)
  let Y:=fun (j:Fin d) (x:Fin d→ℝ)=>w j.val*x j
  have I:iIndepFun X (normalCells (fun _=>1) d):=iIndepFun_pi (μ:=G) (X:=fun _ (z:ℝ)=>z) (fun _=>measurable_id.aemeasurable)
  have J:iIndepFun Y (normalCells (fun _=>1) d):=I.comp (fun i z=>w i.val*z) (fun _=>measurable_const.mul measurable_id)
  have H (j:Fin d):HasLaw (Y j) (gaussianReal 0 (squarePrice w j.val)) (normalCells (fun _=>1) d):=by
    have H0:HasLaw (X j) (gaussianReal 0 1) (normalCells (fun _=>1) d):=(measurePreserving_eval G j).hasLaw
    have eq:NNReal.mk (w j.val^2) (sq_nonneg _)=squarePrice w j.val:=by
      apply NNReal.coe_injective;rw [NNReal.coe_mk];rfl
    simpa only [mul_zero,mul_one,Y,X,eq,Function.eval] using gaussianReal_const_mul H0 (w j.val)
  have T:=finite_mixed_sum_law Y (fun j=>gaussianReal 0 (squarePrice w j)) J (fun i=>measurable_const.mul (measurable_pi_apply i)) H
  rw [gaussian_array_total] at T
  apply T.congr;filter_upwards with x
  simp only [Finset.sum_apply,linearCellTotal,Y]

theorem true_gaussian_weight_price (d p:ℕ) (w:ℕ→ℝ) {a:ℝ}(a0:0≤a)(W:∀i∈range d,|w i|≤a):
    let Q:=normalCells (fun _=>1) d
    Integrable (fun z=>|linearCellTotal w z|^p) Q ∧
      (∫z,|linearCellTotal w z|^p ∂Q)≤(a*sqrt (d:ℝ))^p*normalMoment p:=by
  intro Q
  let V:=∑i∈range d,squarePrice w i
  have H:HasLaw (linearCellTotal w) (gaussianReal 0 V) Q:=linear_unit_cells d w
  have S:(V:ℝ)≤(d:ℝ)*a^2:=by
    have E:=sum_le_sum (s:=range d) (fun i hi=>sq_le_sq.mpr ((W i hi).trans_eq (abs_of_nonneg a0).symm))
    change (↑(∑i∈range d,squarePrice w i):ℝ)≤_
    have sqval (i:ℕ):((squarePrice w i:NNReal):ℝ)=w i^2:=rfl
    rw [NNReal.coe_sum];simp_rw [sqval];simpa only [sum_const,nsmul_eq_mul,card_range] using E
  have B:sqrt (V:ℝ)≤a*sqrt (d:ℝ):=by
    apply Real.sqrt_le_iff.mpr ⟨mul_nonneg a0 (Real.sqrt_nonneg _),?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),mul_comm];exact S
  have m:MemLp (fun z:ℝ=>z) p (gaussianReal 0 V):=memLp_id_gaussianReal' p (by simp)
  have F:Integrable (fun z:ℝ=>|z|^p) (gaussianReal 0 V):=by simpa only [Real.norm_eq_abs] using m.integrable_norm_pow'
  have I:(∫z,|linearCellTotal w z|^p ∂Q)=(sqrt (V:ℝ))^p*normalMoment p:=
    (H.integral_comp (f:=fun z:ℝ=>|z|^p) (by fun_prop)).trans (gaussian_moment_scale V p)
  exact ⟨H.integrable_comp F,I.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) B p) (integral_nonneg (fun _=>by positivity)))⟩

theorem min_weight_index_difference (L i k:ℕ)(Lp:0<L):
    rowWeight (k+1) L i-rowWeight k L i=if k<L+i then (1:ℝ)/(L+i:ℕ) else 0:=by
  have P:0<((L+i:ℕ):ℝ):=by exact_mod_cast (show 0<L+i by omega)
  by_cases e:k<L+i
  · have a:((k:ℝ)+1)/((L+i:ℕ):ℝ)≤1:=(div_le_one P).mpr (by exact_mod_cast e)
    have b:(k:ℝ)/((L+i:ℕ):ℝ)≤1:=(div_le_one P).mpr (by exact_mod_cast e.le)
    simp only [rowWeight,Nat.cast_succ,ite_eq_left e,min_eq_right a,min_eq_right b]
    ring
  · have a:1≤(k:ℝ)/((L+i:ℕ):ℝ):=(one_le_div P).mpr (by exact_mod_cast (Nat.le_of_not_gt e))
    have b:1≤((k:ℝ)+1)/((L+i:ℕ):ℝ):=a.trans (div_le_div_of_nonneg_right (by linarith) P.le)
    simp only [rowWeight,Nat.cast_succ,ite_eq_right e,min_eq_left a,min_eq_left b,sub_self]

theorem min_weight_index_price (L k:ℕ) (Lp:0<L):
   ∀i:ℕ,|rowWeight (k+1) L i-rowWeight k L i|≤1/(L:ℝ):=by
  intro i
  rw [min_weight_index_difference L i k Lp]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast Lp) (by exact_mod_cast (show L≤L+i by omega))
  · simp

#print axioms true_gaussian_weight_price
#print axioms min_weight_index_price
end KiwiLean.R007.BlockFourier
