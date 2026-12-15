import KiwiLean.R400.FixedSchifferExterior
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact local preimage of a marked point under damped motion

Apply the strict inverse function theorem to (t,z) ↦ (t,Φ_t(z)).
Its derivative at (0,z_i) is the triangular shear
(dt,dz) ↦ (dt,dz+dt·v(z_i)); the inverse shear supplies the actual
negative velocity of the moved mark. No quasiconformal map is used.
-/

namespace KiwiLean.R400.FixedSchifferMarkInverse

open Set Metric Filter Complex
open scoped Topology
open FixedSchifferExterior
noncomputable section

def liftedMotion (C : ℝ) (v : ℂ→ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1,(p.2+p.1*v p.2)/(1+(C:ℂ)*p.1^2))

def shear (speed : ℂ) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toLinearEquiv :=
    { toFun := fun p => (p.1,p.2+p.1*speed)
      invFun := fun p => (p.1,p.2-p.1*speed)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by
        intro p q
        ext
        · rfl
        · change p.2+q.2+(p.1+q.1)*speed = (p.2+p.1*speed)+(q.2+q.1*speed)
          ring
      map_smul' := by
        intro r p
        ext
        · rfl
        · change r*p.2+(r*p.1)*speed = r*(p.2+p.1*speed)
          ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem lifted_zero (C : ℝ) (v : ℂ→ℂ) (z : ℂ) :
    liftedMotion C v (0,z)=(0,z) := by simp [liftedMotion]

theorem liftedMotion_strict_deriv {v : ℂ→ℂ} {z : ℂ} (av : AnalyticAt ℂ v z) (C : ℝ) :
    HasStrictFDerivAt (liftedMotion C v) (shear (v z)).toContinuousLinearMap (0,z) := by
  let X : ℂ × ℂ := (0,z)
  let u := ContinuousLinearMap.fst ℂ ℂ ℂ
  let w := ContinuousLinearMap.snd ℂ ℂ ℂ
  have au : AnalyticAt ℂ (Prod.fst : ℂ × ℂ→ℂ) X := u.analyticAt _
  have aw : AnalyticAt ℂ (Prod.snd : ℂ × ℂ→ℂ) X := w.analyticAt _
  have flowAnalytic : AnalyticAt ℂ (liftedMotion C v) X := by
    have comp := av.comp aw
    have denom : AnalyticAt ℂ (fun p : ℂ × ℂ => 1+(C:ℂ)*p.1^2) X :=
      analyticAt_const.add (analyticAt_const.mul (au.pow 2))
    exact au.prod ((aw.add (au.mul comp)).div denom (by simp [X]))
  have du : HasFDerivAt (Prod.fst : ℂ × ℂ→ℂ) u X := hasFDerivAt_fst
  have dw : HasFDerivAt (Prod.snd : ℂ × ℂ→ℂ) w X := hasFDerivAt_snd
  have dv := av.differentiableAt.hasFDerivAt.comp X dw
  have den := (((du.pow 2).const_mul (C:ℂ))).const_add (1:ℂ)
  have dInv := (hasFDerivAt_inv (by simp [X] : 1+(C:ℂ)*X.1^2 ≠ 0)).comp X den
  have parts := du.prodMk ((dw.add (du.mul dv)).mul dInv)
  have form : (fun p : ℂ × ℂ => (p.1,(p.2+p.1*v p.2)*(1+(C:ℂ)*p.1^2)⁻¹)) =
      liftedMotion C v := by funext p; simp only [liftedMotion,div_eq_mul_inv]
  change HasFDerivAt (fun p : ℂ × ℂ => (p.1,(p.2+p.1*v p.2)*(1+(C:ℂ)*p.1^2)⁻¹)) _ X at parts
  rw [form] at parts
  have exactDeriv : HasFDerivAt (liftedMotion C v) (shear (v z)).toContinuousLinearMap X := by
    apply parts.congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · simp [X,u,w,shear,mul_comm]
  exact flowAnalytic.hasStrictFDerivAt.congr_fderiv exactDeriv.fderiv

/-- The true preimage branch, with the exact first-order displacement;
all equalities hold on a two-sided real interval about zero. -/
theorem exists_moving_preimage {v : ℂ→ℂ} {z : ℂ} (av : AnalyticAt ℂ v z) (C : ℝ) :
    ∃ p : ℝ→ℂ, p 0=z ∧ HasDerivAt p (-(v z)) 0 ∧
      ∀ᶠ t : ℝ in nhds (0:ℝ), adjustedMotion C v t (p t)=z := by
  let E := shear (v z)
  have hs : HasStrictFDerivAt (liftedMotion C v) E.toContinuousLinearMap (0,z) :=
    liftedMotion_strict_deriv av C
  let L := hs.localInverse (liftedMotion C v) E (0,z)
  have base : L (0,z)=(0,z) := by
    have h := hs.localInverse_apply_image
    rw [lifted_zero C v z] at h
    exact h
  let p : ℝ→ℂ := fun t => (L ((t:ℂ),z)).2
  have start : p 0=z := by
    change (L (((0:ℝ):ℂ),z)).2=z
    rw [Complex.ofReal_zero,base]
  have derivative : HasDerivAt p (-(v z)) 0 := by
    let g : ℂ→ℂ × ℂ := fun t => (t,z)
    have dg : HasDerivAt g (1,0) 0 :=
      (hasDerivAt_id (0:ℂ)).prodMk (hasDerivAt_const 0 z)
    have dL : HasFDerivAt L E.symm.toContinuousLinearMap (g 0) := by
      change HasFDerivAt L E.symm.toContinuousLinearMap (0,z)
      rw [← lifted_zero C v z]
      exact hs.to_localInverse.hasFDerivAt
    have d1 := dL.comp_hasDerivAt 0 dg
    have ds := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 d1
    have expected : HasDerivAt (fun s : ℂ => (L (s,z)).2) (-(v z)) 0 := by
      apply ds.congr_deriv
      change (0:ℂ)-1*v z=-(v z)
      simp
    exact expected.comp_ofReal
  have ev : ∀ᶠ w in nhds ((0:ℂ),z), liftedMotion C v (L w)=w := by
    rw [← lifted_zero C v z]
    exact hs.eventually_right_inverse
  have cont : ContinuousAt (fun t : ℝ => ((t:ℂ),z)) 0 := by fun_prop
  have moved := cont.eventually (show ∀ᶠ w in nhds (((0:ℝ):ℂ),z),
    liftedMotion C v (L w)=w from by simpa only [Complex.ofReal_zero] using ev)
  refine ⟨p,start,derivative,?_⟩
  filter_upwards [moved] with t eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change (L ((t:ℂ),z)).1=(t:ℂ) at first
  change ((L ((t:ℂ),z)).2+(L ((t:ℂ),z)).1*v (L ((t:ℂ),z)).2)/
    (1+(C:ℂ)*(L ((t:ℂ),z)).1^2)=z at second
  rw [first] at second
  simpa only [adjustedMotion,p,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
    using second

end
end KiwiLean.R400.FixedSchifferMarkInverse
