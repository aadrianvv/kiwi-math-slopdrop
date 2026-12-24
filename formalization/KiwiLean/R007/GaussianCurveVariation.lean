import KiwiLean.R007.GaussianLetterObservables
import Mathlib.Analysis.MeanInequalitiesPow
/-! An error bound uniform in the test index of the Durfee cut.
A telescoping in the THRESHOLD k is cheaper than an unjustified
independent-increment assertion about the weighted-threshold curve. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.BlockApprox KiwiLean.R007.Moments
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem maximal_finite_increment (f:ℕ→ℝ) (k t w:ℕ) (ht:t≤w):
  |f (k+t)|≤|f k|+∑j∈range w,|f (k+j+1)-f (k+j)|:=by
  have B:|f (k+t)|≤|f k|+∑j∈range t,|f (k+j+1)-f (k+j)|:=by
    clear ht
    induction t with
    | zero=>simp
    | succ t ih=>
      have R:=abs_sub_le (f (k+t+1)) (f (k+t)) 0
      simp only [sub_zero] at R
      rw [sum_range_succ];simp only [←Nat.add_assoc];linarith only [ih,R]
  exact B.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono ht)
    (fun j _ _=>abs_nonneg (f (k+j+1)-f (k+j)))))

theorem moment_of_sum_abs {Ω:Type*} [MeasurableSpace Ω]{P:Measure Ω} [IsProbabilityMeasure P]
    {n:ℕ} (hn:0<n)(p:ℕ)(X:Fin n→Ω→ℝ)(mX:∀i,Measurable (X i))(C:ℝ)
    (H:∀i,Integrable (fun z=>|X i z|^p) P ∧ (∫z,|X i z|^p ∂P)≤C):
    let B:=fun z=>∑i:Fin n,|X i z|
    Integrable (fun z=>(B z)^p) P ∧ (∫z,(B z)^p ∂P)≤(n:ℝ)^p*C:=by
  intro B
  let c:ℝ:=1/(n:ℝ)
  let A:=fun z=>∑i:Fin n,c*|X i z|^p
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have c0:0≤c:=by dsimp only [c];positivity
  have W:(∑_i:Fin n,c)=1:=by simp [c,N.ne']
  have D(z:Ω):(B z)^p≤(n:ℝ)^p*A z:=by
    have J:=Real.pow_arith_mean_le_arith_mean_pow univ (fun _=>c) (fun i=>|X i z|)
      (fun _ _=>c0) W (fun _ _=>abs_nonneg _) p
    have E:(∑i:Fin n,c*|X i z|)=c*B z:=by rw [mul_sum]
    rw [E,mul_pow] at J
    have m:=mul_le_mul_of_nonneg_left J (pow_nonneg N.le p)
    rw [←mul_assoc,←mul_pow,show (n:ℝ)*c=1 by dsimp [c];field_simp,one_pow,one_mul] at m
    exact m
  have I(i:Fin n):Integrable (fun z=>c*|X i z|^p) P:=(H i).1.const_mul c
  have IA:Integrable A P:=integrable_finsetSum _ (fun i _=>I i)
  have IB:Measurable B:=Finset.measurable_fun_sum _ (fun i _=>by simpa only [Real.norm_eq_abs] using (mX i).norm)
  have RI:Integrable (fun z=>(n:ℝ)^p*A z) P:=IA.const_mul _
  have RB:Integrable (fun z=>(B z)^p) P:=RI.mono' (IB.pow_const p).aestronglyMeasurable
    (ae_of_all _ (fun z=>by rw [Real.norm_of_nonneg (pow_nonneg (sum_nonneg (fun _ _=>abs_nonneg _)) p)];exact D z))
  have EA:(∫z,A z ∂P)≤C:=by
    unfold A;rw [integral_finsetSum _ (fun i _=>I i)];simp_rw [integral_const_mul]
    calc _≤∑_i:Fin n,c*C:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (H i).2 c0
         _=C:=by rw [←sum_mul,W,one_mul]
  refine ⟨RB,(integral_mono RB RI D).trans ?_⟩
  rw [integral_const_mul];exact mul_le_mul_of_nonneg_left EA (pow_nonneg N.le _)

def thresholdCurve {d:ℕ}(L:ℕ)(δ:ℕ→ℝ)(x:Fin d→ℝ)(k:ℕ):ℝ:=
  linearCellTotal (fun i=>rowWeight k L i*δ i) x
theorem curve_step {d:ℕ} (k L:ℕ) (δ:ℕ→ℝ)(x:Fin d→ℝ):
    thresholdCurve L δ x (k+1)-thresholdCurve L δ x k=
      linearCellTotal (fun i=>(rowWeight (k+1) L i-rowWeight k L i)*δ i) x:=by
  unfold thresholdCurve linearCellTotal;rw [←sum_sub_distrib]
  exact sum_congr rfl fun _ _=>by ring

theorem curve_initial_price {d:ℕ}(L K p:ℕ)(lp:0<L)(δ:ℕ→ℝ){ε:ℝ}
    (ep:0≤ε)(D:∀i∈range d,|δ i|≤ε):
    let b:=min 1 ((K:ℝ)/L)
    let Q:=normalCells (fun _=>1) d
    Integrable (fun x=>|thresholdCurve L δ x K|^p) Q ∧
     (∫x,|thresholdCurve L δ x K|^p ∂Q)≤(b*ε*sqrt (d:ℝ))^p*normalMoment p:=by
  intro b Q
  apply true_gaussian_weight_price
  · exact mul_nonneg (le_min zero_le_one (by positivity)) ep
  · intro i hi
    have R:0≤rowWeight K L i:=le_min zero_le_one (by positivity)
    have S:rowWeight K L i≤b:=min_le_min_left _ (div_le_div_of_nonneg_left (Nat.cast_nonneg K)
      (by exact_mod_cast lp) (by exact_mod_cast (show L≤L+i by omega)))
    rw [abs_mul,abs_of_nonneg R];exact mul_le_mul S (D i hi) (abs_nonneg _) (R.trans S)

theorem curve_increment_price {d:ℕ}(L k p:ℕ)(lp:0<L)(δ:ℕ→ℝ){ε:ℝ}
    (ep:0≤ε)(D:∀i∈range d,|δ i|≤ε):
    let Q:=normalCells (fun _=>1) d
    Integrable (fun x=>|thresholdCurve L δ x (k+1)-thresholdCurve L δ x k|^p) Q ∧
     (∫x,|thresholdCurve L δ x (k+1)-thresholdCurve L δ x k|^p ∂Q)≤((1/(L:ℝ))*ε*sqrt (d:ℝ))^p*normalMoment p:=by
  intro Q;simp_rw [curve_step]
  apply true_gaussian_weight_price
  · exact mul_nonneg (by positivity) ep
  · intro i hi;rw [abs_mul]
    exact mul_le_mul (min_weight_index_price L k lp i) (D i hi) (abs_nonneg _) (by positivity)

#print axioms curve_initial_price
#print axioms curve_increment_price
end KiwiLean.R007.BlockFourier
