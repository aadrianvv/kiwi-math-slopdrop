module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! # The actual atomic potential, gradient and chamber Hessian -/

namespace KiwiLean.R192.AtomicGaugeDerivatives

open scoped InnerProductSpace BigOperators
noncomputable section

def response (p t : ℝ) : ℝ := p * |t| ^ (p - 2) * t

theorem response_hasDerivAt {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (response p) (p * (p - 1) * |t| ^ (p - 2)) t := by
  have hpow := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl (abs_ne_zero.mpr ht))).comp t
    (hasDerivAt_abs ht)
  have hraw := (hpow.const_mul p).mul (hasDerivAt_id t)
  have hs : (SignType.sign t : ℝ) * t = |t| := by
    rcases lt_or_gt_of_ne ht with h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [sign_pos h, abs_of_pos h]
  have hp : |t| ^ (p - 2 - 1) * |t| = |t| ^ (p - 2) := by
    rw [← Real.rpow_add_one (abs_ne_zero.mpr ht), sub_add_cancel]
  convert hraw using 1
  · rfl
  · calc
      _ = p * (p - 2) * (|t| ^ (p - 2 - 1) * |t|) + p * |t| ^ (p - 2) := by rw [hp]; ring
      _ = _ := by simp only [Function.comp_apply, id_eq, mul_one]; rw [← hs]; ring

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def potential (p : ℝ) (a : ι → E) (x : E) : ℝ := ∑ i, |⟪a i, x⟫_ℝ| ^ p

def gradient (p : ℝ) (a : ι → E) (x : E) : E :=
  ∑ i, response p ⟪a i, x⟫_ℝ • a i

def hessian (p : ℝ) (a : ι → E) (x : E) : E →L[ℝ] E :=
  ∑ i, ((p * (p - 1) * |⟪a i, x⟫_ℝ| ^ (p - 2)) • innerSL ℝ (a i)).smulRight (a i)

theorem potential_hasFDerivAt {p : ℝ} (hp : 1 < p) (a : ι → E) (x : E) :
    HasFDerivAt (potential p a) (innerSL ℝ (gradient p a x)) x := by
  have h (i : ι) :
      HasFDerivAt (fun y : E => |⟪a i, y⟫_ℝ| ^ p)
        (response p ⟪a i, x⟫_ℝ • innerSL ℝ (a i)) x :=
    (hasDerivAt_abs_rpow _ hp).comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  change HasFDerivAt (fun y : E => ∑ i, |⟪a i, y⟫_ℝ| ^ p)
    (innerSL ℝ (gradient p a x)) x
  simpa only [gradient, map_sum, map_smul] using hs

theorem gradient_hasFDerivAt (p : ℝ) (a : ι → E) (x : E)
    (regular : ∀ i, ⟪a i, x⟫_ℝ ≠ 0) :
    HasFDerivAt (gradient p a) (hessian p a x) x := by
  have h (i : ι) :
      HasFDerivAt (fun y : E => response p ⟪a i, y⟫_ℝ • a i)
        (((p * (p - 1) * |⟪a i, x⟫_ℝ| ^ (p - 2)) • innerSL ℝ (a i)).smulRight (a i)) x :=
    ((response_hasDerivAt (p := p) (regular i)).comp_hasFDerivAt x
      (innerSL ℝ (a i)).hasFDerivAt).smul_const (a i)
  change HasFDerivAt (fun y : E => ∑ i, response p ⟪a i, y⟫_ℝ • a i) (hessian p a x) x
  simpa only [hessian] using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)

theorem hessian_apply (p : ℝ) (a : ι → E) (x y : E) :
    hessian p a x y =
      ∑ i, (p * (p - 1) * |⟪a i, x⟫_ℝ| ^ (p - 2) * ⟪a i, y⟫_ℝ) • a i := by
  simp [hessian, smul_eq_mul]

end
end KiwiLean.R192.AtomicGaugeDerivatives
