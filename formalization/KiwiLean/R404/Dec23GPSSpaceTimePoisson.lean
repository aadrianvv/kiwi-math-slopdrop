import KiwiLean.R404.Dec23GPSUniformPoisson
import KiwiLean.R404.Dec23GPSUniformMarks
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform Laplace-functional approximation for arbitrary *time-dependent*
site tests on independent latent threshold clocks. Unlike independent binary
marking of time bins, a site cannot activate twice; its exact first mark is
one uniform variable. The error is independent of the number of tested sites,
which allows arbitrary random cutoff sets in a critical environment. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks
variable {I : Type*}

def spaceTimeLaplace (S : Finset I) (f : I → Bias → ℝ) :=
  ∫ u : S → Bias, Real.exp (-(∑ i : S, f i (u i))) ∂Measure.pi (fun _ : S => (volume : Measure Bias))
def singleMass (f : Bias → ℝ) := ∫ u, 1-Real.exp (-f u) ∂(volume : Measure Bias)
def spaceTimeMass (S : Finset I) (f : I → Bias → ℝ) := ∑ i ∈ S, singleMass (f i)

theorem integrable_exp_weight {f : Bias → ℝ} (mf : Measurable f) (nn : ∀ u, 0≤f u) :
    Integrable (fun u => Real.exp (-f u)) (volume : Measure Bias) := by
  apply (integrable_const 1).mono' (Real.continuous_exp.measurable.comp mf.neg).aestronglyMeasurable
  exact Eventually.of_forall (fun u => (abs_of_pos (Real.exp_pos _)).trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn u))))

theorem singleMass_le {f : Bias → ℝ} (q : Bias) (mf : Measurable f) (nn : ∀ u,0≤f u)
    (support : ∀ u, q<u → f u=0) : singleMass f ∈ Icc (0:ℝ) q.val := by
  have E := integrable_exp_weight mf nn
  refine ⟨integral_nonneg (fun u => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn u)))),?_⟩
  have h (u : Bias) : 1-Real.exp (-f u) ≤ (Iic q).indicator (fun _ => (1:ℝ)) u := by
    by_cases h : u≤q
    · rw [indicator_of_mem (show u∈Iic q from h)]; linarith only [Real.exp_pos (-f u)]
    · rw [indicator_of_notMem (show u∉Iic q from h),support u (lt_of_not_ge h)]; simp
  have m := integral_mono ((integrable_const (1:ℝ)).sub E) ((integrable_const (1:ℝ)).indicator measurableSet_Iic) h
  change (∫ u : Bias, 1-Real.exp (-f u) ∂(volume : Measure Bias)) ≤ (∫ u : Bias, (Iic q).indicator (fun _ => (1:ℝ)) u ∂(volume : Measure Bias)) at m
  simpa only [singleMass,integral_indicator_const (1:ℝ) measurableSet_Iic,smul_eq_mul,mul_one,
    measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal q.property.1] using m

theorem spaceTimeLaplace_product (S : Finset I) (f : I → Bias → ℝ)
    (mf : ∀ i ∈ S, Measurable (f i)) (nn : ∀ i ∈ S, ∀ u, 0≤f i u) :
    spaceTimeLaplace S f = ∏ i ∈ S, (1-singleMass (f i)) := by
  unfold spaceTimeLaplace
  simp_rw [← Finset.sum_neg_distrib,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (i:S) u => Real.exp (-f i u))]
  rw [← Finset.prod_attach S (fun i => 1-singleMass (f i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [singleMass,integral_sub (integrable_const (1:ℝ)) (integrable_exp_weight (mf i i.property) (nn i i.property))]
  simp

theorem spaceTime_poisson_bound (S : Finset I) (q : Bias) (hh : q.val≤1/2) (f : I → Bias → ℝ)
    (mf : ∀ i ∈ S, Measurable (f i)) (nn : ∀ i ∈ S, ∀ u, 0≤f i u)
    (support : ∀ i ∈ S, ∀ u, q<u → f i u=0) :
    |spaceTimeLaplace S f-Real.exp (-spaceTimeMass S f)| ≤ 2*q.val := by
  let k i := singleMass (f i)
  let w i := k i / q.val
  have bounds (i) (hi : i ∈ S) : k i ∈ Icc (0:ℝ) q.val := singleMass_le q (mf i hi) (nn i hi) (support i hi)
  have W (i) (hi : i ∈ S) : w i ∈ Icc (0:ℝ) 1 := by
    by_cases h : q.val=0
    · simp [w,h]
    · have hq := lt_of_le_of_ne q.property.1 (Ne.symm h)
      exact ⟨div_nonneg (bounds i hi).1 hq.le,(div_le_one hq).mpr (bounds i hi).2⟩
  have E (i) (hi : i∈S) : q.val*w i=k i := by
    by_cases h : q.val=0
    · have B := bounds i hi
      simp only [h,zero_mul]
      exact le_antisymm B.1 (B.2.trans_eq h)
    · dsimp [w]; field_simp
  have H := GPSPoisson.uniform_product_poisson S w q.property.1 hh W
  rw [spaceTimeLaplace_product S f mf nn,spaceTimeMass]
  rw [Finset.mul_sum] at H
  have HP : (∏ i ∈ S, (1-q.val*w i)) = ∏ i ∈ S, (1-k i) :=
    Finset.prod_congr rfl (fun i hi => by rw [E i hi])
  rw [HP,Finset.sum_congr rfl E] at H
  exact H

#print axioms spaceTime_poisson_bound
end KiwiLean.R404.Triangular.GPSMarks
