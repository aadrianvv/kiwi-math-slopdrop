import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Quadratic collar error and stability of marked velocities

For the Schiffer collar blend of the holomorphic inner and outer functions,
the only antiholomorphic derivative comes from differentiating the cutoff.
The exact product identity below plus uniform collar estimates bounds the
Beltrami coefficient by a quadratic error. The last lemma describes why
quadratic displacement of a *supplied* straightener preserves marked
velocities. Neither lemma assumes or claims that straightener exists.
-/

namespace KiwiLean.R400.FixedSchifferStraighteningControl

open Complex Asymptotics Filter
open scoped Topology
noncomputable section

/-- The complex-linear coefficient of a real derivative. -/
def wirtinger (D : ℂ →L[ℝ] ℂ) : ℂ := (D 1 - I * D I)/2

/-- The conjugate-linear coefficient of a real derivative. -/
def wirtingerBar (D : ℂ →L[ℝ] ℂ) : ℂ := (D 1 + I * D I)/2

/-- `χ=0` selects the inner function; `χ=1` selects the outer function. -/
def collarBlend (χ outer inner : ℂ→ℂ) (z : ℂ) : ℂ :=
  inner z + χ z*(outer z-inner z)

theorem wirtingerBar_collarBlend {χ outer inner : ℂ→ℂ} {z A B : ℂ}
    {Dc : ℂ →L[ℝ] ℂ}
    (hχ : HasFDerivAt χ Dc z)
    (ho : HasDerivAt outer A z) (hi : HasDerivAt inner B z) :
    wirtingerBar (fderiv ℝ (collarBlend χ outer inner) z) =
      wirtingerBar Dc * (outer z-inner z) := by
  let outerD := (ContinuousLinearMap.toSpanSingleton ℂ A).restrictScalars ℝ
  let innerD := (ContinuousLinearMap.toSpanSingleton ℂ B).restrictScalars ℝ
  have outR : HasFDerivAt outer outerD z := ho.hasFDerivAt.restrictScalars ℝ
  have inR : HasFDerivAt inner innerD z := hi.hasFDerivAt.restrictScalars ℝ
  have d := inR.add (hχ.mul (outR.sub inR))
  change HasFDerivAt (collarBlend χ outer inner) _ z at d
  rw [d.fderiv]
  have outerAt (u : ℂ) : outerD u=u*A := rfl
  have innerAt (u : ℂ) : innerD u=u*B := rfl
  simp only [wirtingerBar, add_apply, sub_apply, smul_apply, outerAt, innerAt,
    smul_eq_mul, Pi.sub_apply, one_mul]
  ring_nf
  rw [I_sq]
  ring

/-- Pointwise collar estimate. The two matching estimates and the lower bound on the
complex-linear derivative can be made uniform on a compact transition collar. -/
theorem quadratic_beltrami_on_collar {χ outer inner : ℂ→ℂ} {z A B : ℂ}
    {Dc : ℂ →L[ℝ] ℂ} {C D m t : ℝ}
    (hχ : HasFDerivAt χ Dc z)
    (ho : HasDerivAt outer A z) (hi : HasDerivAt inner B z)
    (hC : 0 ≤ C) (hm : 0 < m)
    (cutoff : ‖wirtingerBar Dc‖ ≤ C)
    (matching : ‖outer z-inner z‖ ≤ D*t^2)
    (nondegenerate : m ≤ ‖wirtinger (fderiv ℝ (collarBlend χ outer inner) z)‖) :
    ‖wirtingerBar (fderiv ℝ (collarBlend χ outer inner) z) /
        wirtinger (fderiv ℝ (collarBlend χ outer inner) z)‖ ≤ (C*D/m)*t^2 := by
  let W := fderiv ℝ (collarBlend χ outer inner) z
  change ‖wirtingerBar W / wirtinger W‖ ≤ _
  have diffNonneg : 0 ≤ D*t^2 := (norm_nonneg _).trans matching
  calc
    ‖wirtingerBar W / wirtinger W‖ =
        (‖wirtingerBar Dc‖*‖outer z-inner z‖)/‖wirtinger W‖ := by
      rw [norm_div, wirtingerBar_collarBlend hχ ho hi, norm_mul]
    _ ≤ (C*(D*t^2))/‖wirtinger W‖ :=
      div_le_div_of_nonneg_right (mul_le_mul cutoff matching (norm_nonneg _) hC) (norm_nonneg _)
    _ ≤ (C*(D*t^2))/m :=
      div_le_div_of_nonneg_left (mul_nonneg hC diffNonneg) hm nondegenerate
    _ = (C*D/m)*t^2 := by ring

/-- A path through a mark retains its derivative after a quadratic displacement.
The supplied maps need not a priori be differentiable in the parameter. -/
theorem marked_velocity_of_quadratic_straightening {p : ℝ→ℂ} {v : ℂ}
    (dp : HasDerivAt p v 0) {straighten : ℝ→ℂ→ℂ} (C : ℝ)
    (base : straighten 0 (p 0) = p 0)
    (error : ∀ᶠ t : ℝ in nhds (0:ℝ), ‖straighten t (p t) - p t‖ ≤ C*t^2) :
    HasDerivAt (fun t => straighten t (p t)) v 0 := by
  let e : ℝ→ℂ := fun t => straighten t (p t)-p t
  have baseError : e 0=0 := by simp [e,base]
  have quadratic : e =O[nhds (0:ℝ)] (fun t : ℝ => t^2) :=
    IsBigO.of_bound C (by simpa only [e,Real.norm_eq_abs,abs_pow,sq_abs] using error)
  have firstOrder : e =o[nhds (0:ℝ)] (fun t : ℝ => t) :=
    quadratic.trans_isLittleO (isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by decide))
  have dE : HasDerivAt e 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [zero_add,baseError,sub_zero,smul_zero] using firstOrder
  have dsum := HasDerivAt.add dp dE
  have form : p+e = (fun t => straighten t (p t)) := by
    funext t
    change p t+(straighten t (p t)-p t)=_
    ring
  rw [form,add_zero] at dsum
  exact dsum

end
end KiwiLean.R400.FixedSchifferStraighteningControl
