import KiwiLean.R007.PhysicalClockLimit
import KiwiLean.R007.ExactTiltedChargeMGF
import Mathlib.Analysis.Calculus.Taylor
/-! Genuine finite log partition function and its first two derivatives
for each independent geometric wing. The second derivative is its
physical Gaussian-variance clock, including arbitrarily small ranks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology
def ell (j x:ℝ):ℝ:=-log (1-exp (j*x))
def ell₁ (j x:ℝ):ℝ:=j*exp (j*x)/(1-exp (j*x))
def ell₂ (j x:ℝ):ℝ:=j^2*exp (j*x)/(1-exp (j*x))^2
def cumulant (d:ℕ)(x:ℝ):ℝ:=∑i∈range d,ell ((i:ℝ)+1) x
def first (d:ℕ)(x:ℝ):ℝ:=∑i∈range d,ell₁ ((i:ℝ)+1) x
def second (d:ℕ)(x:ℝ):ℝ:=∑i∈range d,ell₂ ((i:ℝ)+1) x

theorem ell_first {j x:ℝ}(p:0<j)(h:x<0):HasDerivAt (ell j) (ell₁ j x) x:=by
  have E:HasDerivAt (fun z:ℝ=>exp (j*z)) (exp (j*x)*j) x:=by
    simpa only[id_eq,mul_one] using ((hasDerivAt_id x).const_mul j).exp
  have P:(1:ℝ)-exp (j*x)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg p h))).ne'
  apply ((E.const_sub 1).log P).neg.congr_deriv
  unfold ell₁;ring

theorem ell_second {j x:ℝ}(p:0<j)(h:x<0):HasDerivAt (ell₁ j) (ell₂ j x) x:=by
  have E:HasDerivAt (fun z:ℝ=>exp (j*z)) (exp (j*x)*j) x:=by
    simpa only[id_eq,mul_one] using ((hasDerivAt_id x).const_mul j).exp
  have P:(1:ℝ)-exp (j*x)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg p h))).ne'
  apply ((E.const_mul j).div (E.const_sub 1) P).congr_deriv
  unfold ell₂;ring

theorem cumulant_deriv (d:ℕ){x:ℝ}(h:x<0):HasDerivAt (cumulant d) (first d x) x:=
  HasDerivAt.fun_sum (fun i _=>ell_first (by positivity:0<(i:ℝ)+1) h)
theorem first_deriv (d:ℕ){x:ℝ}(h:x<0):HasDerivAt (first d) (second d x) x:=
  HasDerivAt.fun_sum (fun i _=>ell_second (by positivity:0<(i:ℝ)+1) h)

theorem second_near (d:ℕ){x:ℝ}(h:x<0):iteratedDeriv 2 (cumulant d) x=second d x:=by
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  apply Eq.trans _ (first_deriv d h).deriv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds h] with z hz using (cumulant_deriv d hz).deriv

theorem second_clock (d:ℕ) {M:ℝ}(p:0<M):
    second d (-1/M)=M^2*∑i∈range d,cellSD (((i:ℝ)+1)/M)^2:=by
  unfold second;rw[mul_sum]
  apply sum_congr rfl;intro i _
  let j:ℝ:=(i:ℝ)+1
  have eq:j*(-1/M)=-(j/M):=by ring
  change ell₂ j (-(1:ℝ)/M)=M^2*(cellSD (j/M))^2
  have E: exp (-(j/M)/2)^2=exp (-(j/M)):=by
    rw[sq,←exp_add];congr 1;ring
  unfold ell₂ cellSD
  rw [eq,mul_pow,div_pow,E]
  have J:(j/M)^2*M^2=j^2:=by field_simp [p.ne']
  linear_combination -(exp (-(j/M))/(1-exp (-(j/M)))^2)*J

theorem log_partition_factor {x:ℝ}(hx:x<0)(d:ℕ):
    exp (-(cumulant d x))=sideFactor ⟨exp x,⟨exp_pos _,exp_lt_one_iff.mpr hx⟩⟩ d:=by
  unfold cumulant sideFactor
  rw [←sum_neg_distrib,Real.exp_sum,←Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl;intro i _
  change exp (-ell ((i.val:ℝ)+1) x)=1-(exp x)^(i.val+1)
  simp only [ell,neg_neg]
  have P:0<1-exp (((i.val:ℝ)+1)*x):=sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hx))
  rw [exp_log P,←exp_nat_mul,Nat.cast_add_one]

#print axioms second_near
#print axioms second_clock
#print axioms log_partition_factor
end KiwiLean.R007.BlockFourier.Temperature
