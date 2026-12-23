import KiwiLean.R404.FiniteBernoulliMonotoneCoupling
import Mathlib.Analysis.Real.Sqrt

/-! A finite independent-colour tilt estimate. For every labelled configuration the
product of its masses at p and 1-p is the same. Cauchy--Schwarz on the *event*, with
no monotonicity assumption and no division by a possible zero mass, yields the bound. -/
namespace KiwiLean.R404.FiniteBias
open Set MeasureTheory Finset
open scoped ENNReal Classical BigOperators
noncomputable section

def half : Icc (0:ℝ) 1 := ⟨1/2, by norm_num⟩

private theorem atomic_real {α : Type*} [Fintype α] (p : Icc (0:ℝ) 1) (E : Set (α→Bool)) :
    (finiteColorLaw p).real E=eventWeight (colorWeight (p:ℝ)) E := by
  rw [measureReal_def,finiteColorLaw_eq_atomic,atomicWeightMeasure_apply _ (colorWeight_nonneg p.2.1 p.2.2),
    ENNReal.toReal_ofReal (eventWeight_nonneg (colorWeight_nonneg p.2.1 p.2.2) _)]

private theorem atom_pair {α : Type*} [Fintype α] (p : ℝ) (a : α→Bool) :
    colorWeight p a * colorWeight (1-p) a = (p*(1-p))^(Fintype.card α) := by
  have H (b : Bool) : boolWeight p b*boolWeight (1-p) b=p*(1-p) := by
    cases b with
    | false => simp only [boolWeight]; ring
    | true => rfl
  simp only [colorWeight,← Finset.prod_mul_distrib,H,Finset.prod_const,Finset.card_univ]

private theorem half_weight {α : Type*} [Fintype α] (a : α→Bool) :
    colorWeight (1/2) a=(1/2:ℝ)^Fintype.card α := by
  have H (b : Bool) : boolWeight (1/2) b=1/2 := by cases b <;> norm_num [boolWeight]
  simp only [colorWeight,H,Finset.prod_const,Finset.card_univ]

/-- Joint p versus reflected-p inequality with the exact finite-dimensional factor;
valid for p=0, p=1, and arbitrary nonmonotone cylinders too. -/
theorem finite_event_tilt {α : Type*} [Fintype α] (p : Icc (0:ℝ) 1) (E : Set (α→Bool)) :
    (4*(p:ℝ)*(1-(p:ℝ)))^(Fintype.card α) * ((finiteColorLaw half).real E)^2 ≤
      (finiteColorLaw p).real E * (finiteColorLaw (unitInterval.symm p)).real E := by
  classical
  let d := 4*(p:ℝ)*(1-(p:ℝ))
  have d0 : 0≤d := mul_nonneg (mul_nonneg (by norm_num) p.2.1) (sub_nonneg.mpr p.2.2)
  let N := Fintype.card α
  have hs : (Real.sqrt d ^ N)^2=d^N := by rw [pow_right_comm,Real.sq_sqrt d0]
  have h (a : α→Bool) :
      d^N * (colorWeight (1/2) a)^2 = colorWeight (p:ℝ) a*colorWeight (1-(p:ℝ)) a := by
    rw [atom_pair,half_weight,pow_right_comm,←mul_pow]
    change (d*(1/2:ℝ)^2)^N=((p:ℝ)*(1-(p:ℝ)))^N
    congr 1; dsimp [d]; ring
  let u (a : α→Bool) := if a∈E then colorWeight (p:ℝ) a else 0
  let v (a : α→Bool) := if a∈E then colorWeight (1-(p:ℝ)) a else 0
  let w (a : α→Bool) := if a∈E then colorWeight (1/2) a else 0
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (α→Bool))
    (r:=fun a => (Real.sqrt d)^N * w a) (f:=u) (g:=v)
    (fun a _ => by by_cases e:a∈E <;> simp [u,e,colorWeight_nonneg p.2.1 p.2.2 a])
    (fun a _ => by by_cases e:a∈E <;> simp [v,e,colorWeight_nonneg (sub_nonneg.mpr p.2.2) (by linarith [p.2.1] : 1-(p:ℝ)≤1) a])
    (fun a _ => by
      by_cases e:a∈E
      · simpa only [u,v,w,ite_eq_left e,mul_pow,hs] using (h a).le
      · simp [u,v,w,e])
  rw [←Finset.mul_sum,mul_pow,hs] at H
  simpa only [atomic_real,half,unitInterval.coe_symm_eq,d,N,eventWeight,u,v,w] using H

theorem finite_event_lower {α : Type*} [Fintype α] (p : Icc (0:ℝ) 1) (E : Set (α→Bool)) :
    (4*(p:ℝ)*(1-(p:ℝ)))^(Fintype.card α) * ((finiteColorLaw half).real E)^2 ≤
      (finiteColorLaw p).real E :=
  (finite_event_tilt p E).trans (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)

/-- The area-times-bias-squared condition loses at most a factor two. -/
theorem window_factor (N : ℕ) {p : ℝ} (p₀ : 0≤p) (p₁ : p≤1)
    (area : 8*(N:ℝ)*(p-1/2)^2≤1) : 1/2 ≤ (4*p*(1-p))^N := by
  let r := 4*(p-1/2)^2
  have r0 : 0≤r := by dsimp [r]; positivity
  have r1 : r≤1 := by dsimp [r]; nlinarith only [mul_nonneg p₀ (sub_nonneg.mpr p₁)]
  have base : 4*p*(1-p)=1-r := by dsimp [r]; ring
  have bern (n : ℕ) : 1-(n:ℝ)*r≤(1-r)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr r1)
      nlinarith only [h, mul_nonneg (show 0≤(n:ℝ) by positivity) (sq_nonneg r)]
  rw [base]
  refine le_trans ?_ (bern N)
  dsimp [r]
  linarith only [area]

#print axioms finite_event_tilt
#print axioms window_factor
end
end KiwiLean.R404.FiniteBias
