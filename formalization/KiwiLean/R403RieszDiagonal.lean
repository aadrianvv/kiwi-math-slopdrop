import KiwiLean.R403RieszBasis

/-! # Diagonal operators for the segment lifting step

We use a uniform bound only on the support of the given measure.
The sequence-space and function-space versions have deliberately
parallel interfaces.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology

noncomputable section
namespace KiwiLean.R403.Riesz

variable {ι : Type*} {C : ℝ} {a : ι → ℂ}

private def diagValue (h : ∀ i, ‖a i‖ ≤ C) (x : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => a i * x i, (lp.memℓp (C • x)).mono' fun i => by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((h i).trans (Real.le_norm_self _)) (norm_nonneg _)⟩

private theorem diag_bound (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) (x : ℓ²(ι, ℂ)) :
    ‖diagValue h x‖ ≤ C * ‖x‖ := by
  calc
    _ ≤ ‖C • x‖ := by
      refine lp.norm_mono two_ne_zero fun i => ?_
      change ‖a i * x i‖ ≤ ‖(C • x) i‖
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, norm_mul]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hC]

def diag (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  let D : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) := {
    toFun := diagValue h
    map_add' := fun x y => lp.ext (funext fun i => mul_add (a i) (x i) (y i))
    map_smul' := fun r x => lp.ext (funext fun i => mul_left_comm (a i) r (x i)) }
  D.mkContinuous C (diag_bound hC h)

theorem diag_apply (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) (x : ℓ²(ι, ℂ)) (i : ι) :
    diag hC h x i = a i * x i := rfl

theorem norm_diag_le (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) : ‖diag hC h‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (diag_bound hC h)

theorem diag_impulse (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) (i : ι) :
    diag hC h (impulse i) = a i • impulse i := by
  refine lp.ext (funext fun j => ?_)
  rw [diag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases he : j = i
  · rw [he]
  · rw [impulse, lp.single_apply_ne _ _ _ he, mul_zero, mul_zero]

/-- A bounded scalar multiplier uniformly away from zero. -/
theorem exists_diagEquiv (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C)
    {δ : ℝ} (hd : 0 < δ) (hl : ∀ i, δ ≤ ‖a i‖) :
    ∃ D : ℓ²(ι, ℂ) ≃L[ℂ] ℓ²(ι, ℂ), ∀ i, D (impulse i) = a i • impulse i := by
  have hn : ∀ i, a i ≠ 0 := fun i => norm_pos_iff.mp (hd.trans_le (hl i))
  have hi : ∀ i, ‖(a i)⁻¹‖ ≤ δ⁻¹ := fun i => by
    rw [norm_inv, ← one_div, ← one_div]; exact one_div_le_one_div_of_le hd (hl i)
  let A := diag hC h
  have hA : Function.Injective A := by
    intro x y he
    exact lp.ext (funext fun i => mul_left_cancel₀ (hn i)
      (congrArg (fun z : ℓ²(ι, ℂ) => z i) he))
  have hs : Function.Surjective A := by
    intro y
    refine ⟨diag (inv_nonneg.mpr hd.le) hi y, lp.ext (funext fun i => ?_)⟩
    exact mul_inv_cancel_left₀ (hn i) (y i)
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA)
    (LinearMap.range_eq_top.mpr hs), diag_impulse hC h⟩

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {w : E → ℂ}

private def mulValue (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  MemLp.toLp (fun x => w x * f x)
    ((Lp.memLp f).of_le_mul (c := C) (hw.mul (Lp.memLp f).aestronglyMeasurable)
      (hc.mono fun x hx => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

private theorem mulValue_coe (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp ℂ 2 μ) : ⇑(mulValue hw hc f) =ᵐ[μ] (fun x => w x * f x) := MemLp.coeFn_toLp _

private theorem mulValue_bound (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp ℂ 2 μ) : ‖mulValue hw hc f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hc, mulValue_coe hw hc f] with x hx he
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def multiply (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := mulValue hw hc
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [mulValue_coe hw hc (f+g), Lp.coeFn_add f g, mulValue_coe hw hc f,
        mulValue_coe hw hc g, Lp.coeFn_add (mulValue hw hc f) (mulValue hw hc g)]
        with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₂, h₅, Pi.add_apply, h₃, h₄, mul_add]
    map_smul' := by
      intro r f
      apply Lp.ext
      filter_upwards [mulValue_coe hw hc (r • f), Lp.coeFn_smul r f, mulValue_coe hw hc f,
        Lp.coeFn_smul r (mulValue hw hc f)] with x h₁ h₂ h₃ h₄
      simp only [RingHom.id_apply, h₁, h₂, h₄, Pi.smul_apply, h₃, smul_eq_mul, mul_left_comm] }
  T.mkContinuous C (mulValue_bound hw hc)

theorem multiply_coe (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp ℂ 2 μ) : ⇑(multiply hw hc f) =ᵐ[μ] (fun x => w x * f x) := mulValue_coe hw hc f

theorem norm_multiply_le (hw : AEStronglyMeasurable w μ) (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (hC : 0 ≤ C) : ‖multiply hw hc‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (mulValue_bound hw hc)

end KiwiLean.R403.Riesz

