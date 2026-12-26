import KiwiLean.R033.PrimitiveProfile
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! The 1 or 3 actual middle coefficients left over when an even Kac polynomial
is read from both ends. Uniform physical comparison and unconditional squared
price require no independence or fourth moments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

def middleSlots (n:ℕ):Finset ℕ:=Finset.Icc (2*(n/4)) (n-2*(n/4))
def middleMark (n:ℕ)(R:ℝ)(x:ℕ→ℝ):ℝ:=(∑j∈middleSlots n,|x j|)/sqrt R

theorem middle_slots_size {n:ℕ}(hn:Even n):
    (middleSlots n).card=1 ∨ (middleSlots n).card=3:=by
  obtain ⟨k,hk⟩:=hn
  simp only [middleSlots,Nat.card_Icc]
  omega

theorem middle_locations (n:ℕ){j:ℕ}(hj:j∈middleSlots n):
    (2*(n/4)+2:ℕ)≤j+2 ∧ (2*(n/4)+2:ℕ)≤n-j+2:=by
  obtain ⟨d,e⟩:=Finset.mem_Icc.mp hj
  omega

theorem middle_read (n:ℕ)(x:ℕ→ℝ)(b opposite:Bool)(t:ℝ):
    let R:ℝ:=2*((n/4:ℕ):ℝ)+2
    let s:ℝ:=if b then -1 else 1
    |∑j∈middleSlots n,pulse t ((if opposite then (n-j:ℕ) else j:ℕ)+2)*(s^j*x j)|≤
      sqrt 2*middleMark n R x*blockProfile (log R) t:=by
  dsimp only
  let R:ℝ:=2*((n/4:ℕ):ℝ)+2
  let s:ℝ:=if b then -1 else 1
  have pos:0<R:=by dsimp only [R];positivity
  have h₁: |s|=1:=by cases b <;>norm_num [s]
  have dec:Antitone (pulse t):=by
    intro i j ij
    unfold pulse
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ij (neg_nonpos.mpr (exp_pos _).le))
  have term(j:ℕ)(hj:j∈middleSlots n):
      |pulse t ((if opposite then (n-j:ℕ) else j:ℕ)+2)*(s^j*x j)|≤pulse t R*|x j|:=by
    rw [abs_mul,abs_mul,abs_pow,h₁,one_pow,one_mul,abs_of_nonneg (pulse_nonneg _ _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply dec
    cases opposite with
    | false=>simp only [Bool.false_eq_true,ite_false];dsimp only [R];exact_mod_cast (middle_locations n hj).1
    | true=>simp only [ite_true];dsimp only [R];exact_mod_cast (middle_locations n hj).2
  let S:ℝ:=∑j∈middleSlots n,|x j|
  have S0:0≤S:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have w:0<sqrt R:=sqrt_pos.mpr pos
  have f:=mul_le_mul_of_nonneg_right (normalized_pulse_bound pos t) (div_nonneg S0 w.le)
  calc _ ≤ _ :=Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑j∈middleSlots n,pulse t R*|x j|:=Finset.sum_le_sum term
       _ = (pulse t R*sqrt R)*(S/sqrt R):=by rw [←Finset.mul_sum];dsimp only [S];field_simp
       _ ≤ _ :=f
       _ = _ :=by unfold middleMark;dsimp only [S];ring

theorem middle_squared_price {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)
    (X:ℕ→Ω→ℝ)(mx:∀j,Measurable (X j))
    (ix:∀j,Integrable (fun w=>X j w^2) P)(ux:∀j,(∫w,X j w^2 ∂P)≤1)
    {n:ℕ}(hn:Even n){R:ℝ}(rp:0<R):
    Integrable (fun w=>middleMark n R (fun j=>X j w)^2) P ∧
    (∫w,middleMark n R (fun j=>X j w)^2 ∂P)≤9/R:=by
  let S:=middleSlots n
  let V:=fun w=> (3/R)*(∑j∈S,X j w^2)
  have sc:(S.card:ℝ)≤3:=by rcases middle_slots_size hn with h|h <;>dsimp only [S] <;>rw [h] <;>norm_num
  have I:Integrable (fun w=>∑j∈S,X j w^2) P:=integrable_finsetSum S (fun j _=>ix j)
  have J:Integrable V P:=I.const_mul _
  have B(w:Ω):middleMark n R (fun j=>X j w)^2≤V w:=by
    have H:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i=>|X i w|)
    simp only [sq_abs] at H
    change ((∑j∈S,|X j w|)/sqrt R)^2≤(3/R)*∑j∈S,X j w^2
    rw [div_pow,Real.sq_sqrt rp.le,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_right sc (Finset.sum_nonneg (fun j _=>sq_nonneg _)))) rp.le
  have mf:Measurable (fun w=>middleMark n R (fun j=>X j w)^2):=
    ((Finset.measurable_fun_sum S (fun j _=>(continuous_abs.measurable.comp (mx j)))).div_const (sqrt R)).pow_const 2
  have ie:Integrable (fun w=>middleMark n R (fun j=>X j w)^2) P:=
    J.mono' mf.aestronglyMeasurable (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact B w))
  refine ⟨ie,(integral_mono ie J B).trans ?_⟩
  change (∫w,(3/R)*(∑j∈S,X j w^2) ∂P)≤_
  rw [integral_const_mul,integral_finsetSum S (fun j _=>ix j)]
  have sum:(∑j∈S,∫w,X j w^2 ∂P)≤3:=by
    calc _ ≤ ∑_j∈S,(1:ℝ):=Finset.sum_le_sum (fun j _=>ux j)
         _ = (S.card:ℝ):=by simp
         _ ≤ _:=sc
  exact (mul_le_mul_of_nonneg_left sum (by positivity : 0≤(3:ℝ)/R)).trans_eq (by ring)
#print axioms middle_read
#print axioms middle_squared_price
end KiwiLean.R033
