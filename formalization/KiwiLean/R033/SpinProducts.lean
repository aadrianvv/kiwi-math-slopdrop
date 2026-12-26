import KiwiLean.R033.SpinCrossing

/-! Products of signs at finite sets of observations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {ι : Type*}

def spinProd (I : Finset ι) (x : ι → ℝ) : ℝ := ∏ i ∈ I, spin (x i)

@[simp] theorem abs_spinProd (I : Finset ι) (x : ι → ℝ) : |spinProd I x| = 1 := by
  simp [spinProd,Finset.abs_prod]

theorem measurable_spinProd (I : Finset ι) {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ι → ℝ}
    (m : ∀ i, Measurable (fun w => X w i)) :
    Measurable (fun w => spinProd I (X w)) :=
  Finset.measurable_prod I fun i _ => measurable_spin.comp (m i)

theorem integrable_spinProd (I : Finset ι) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ι → ℝ} (m : ∀ i, Measurable (fun w => X w i)) :
    Integrable (fun w => spinProd I (X w)) P :=
  (integrable_const (1:ℝ)).mono' (measurable_spinProd I m).aestronglyMeasurable
    (ae_of_all _ fun w => by simp)

theorem spinProd_tendsto {α : Type*} {l : Filter α} (I : Finset ι)
    {x : ι → ℝ} {f : α → ι → ℝ} (xn : ∀ i ∈ I, x i ≠ 0)
    (t : ∀ i ∈ I, Tendsto (fun u => f u i) l (𝓝 (x i))) :
    Tendsto (fun u => spinProd I (f u)) l (𝓝 (spinProd I x)) :=
  tendsto_finsetProd I (fun i hi => spin_tendsto (xn i hi) (t i hi))

theorem spinProd_congr {I : Finset ι} {x y : ι → ℝ} (e : ∀ i ∈ I, x i = y i) :
    spinProd I x = spinProd I y := by
  exact Finset.prod_congr rfl fun i hi => congrArg spin (e i hi)

def spinMoment (G : PathLaw stationary) (I : Finset ι) (t : ι → ℝ) : ℝ :=
  ∫ w, spinProd I (fun i => G.X (t i) w) ∂G.μ

theorem sech_nonzero_finset (G : PathLaw stationary) (I : Finset ι) (t : ι → ℝ) :
    ∀ᵐ w ∂G.μ, ∀ i ∈ I, G.X (t i) w ≠ 0 :=
  (ae_ball_iff I.countable_toSet).mpr (fun _ _ => sech_nonzero G _)

theorem sech_arg_pos {s t : ℝ} (h : s < t) : 0 < arg (t-s) := by
  rw [arg,tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)

theorem sech_arg_neg {s t : ℝ} (h : t < s) : arg (t-s) < 0 := by
  rw [arg,tanh_eq_sinh_div_cosh]
  exact div_neg_of_neg_of_pos (sinh_neg_iff.mpr (by linarith)) (cosh_pos _)

theorem sech_arg_ne {s t : ℝ} (h : t ≠ s) : arg (t-s) ≠ 0 :=
  h.lt_or_gt.elim (fun l => (sech_arg_neg l).ne) (fun g => (sech_arg_pos g).ne')

@[simp] theorem sechLift_self (G : PathLaw stationary) (s : ℝ) (z : G.Ω × ℝ) :
    sechLift G s z s = z.2 := by
  simp [sechLift,arg,stationary,tanh_eq_sinh_div_cosh]

theorem sechLift_apply (G : PathLaw stationary) (s : ℝ) (z : G.Ω × ℝ) (t : ℝ) :
    sechLift G s z t = arg (t-s)*G.X t z.1 + stationary t s*z.2 := rfl

variable [LinearOrder ι]
def spinParity (I : Finset ι) (j : ι) : ℝ :=
  ∏ i ∈ I, if i < j then (-1:ℝ) else 1

@[simp] theorem spinParity_erase (I : Finset ι) (j : ι) :
    spinParity (I.erase j) j = spinParity I j := by
  exact Finset.prod_erase I (by simp)

theorem spinProd_arg {I : Finset ι} {t : ι → ℝ} (ht : StrictMono t)
    {j : ι} (x : ι → ℝ) (ne : ∀ i ∈ I, x i ≠ 0) :
    spinProd (I.erase j) (fun i => arg (t i-t j)*x i) =
      spinParity I j * spinProd (I.erase j) x := by
  rw [←spinParity_erase I j,spinParity,spinProd,spinProd,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨nij,im⟩ := Finset.mem_erase.mp hi
  rcases nij.lt_or_gt with h|h
  · rw [ite_eq_left h,←neg_neg (arg _),neg_mul,spin_neg
      (mul_ne_zero (neg_pos.mpr (sech_arg_neg (ht h))).ne' (ne i im)),
      spin_pos_mul (neg_pos.mpr (sech_arg_neg (ht h))),neg_one_mul]
  · rw [ite_eq_right h.not_gt,one_mul,spin_pos_mul (sech_arg_pos (ht h))]

end KiwiLean.R033
