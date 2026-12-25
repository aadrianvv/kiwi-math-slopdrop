import KiwiLean.R420.CircuitTraceResidue
import KiwiLean.R420.CircuitGhostRaw

/-! # Exact rank-one jump of every signed physical raw pairing

The formula includes middle powers r=0, singleton flips and ghost coordinates.
It compares the two physical rings at the SAME arbitrary support vector, with
no positivity or chamber requirement on that test support. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature MvPolynomial
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ

def evalReps (c : V→ℝ) (i : ℕ) : Reps V i→ₗ[ℝ] ℝ :=
  (aeval c : M→ₐ[ℝ] ℝ).toLinearMap.comp (homogeneousSubmodule V ℝ i).subtype

theorem eval_form (c s : V→ℝ) : aeval c (form s)=value c s := by
  simp [form,value]

theorem rank_one_raw {f : W→V} {g : U→V} (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (c : V→ℝ) (α μ : ℝ)
    (factor : ∀p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p)
    (s : V→ℝ) (i r : ℕ) (size : i+i+r=d) (x y : Reps V i) :
    ghostRaw i₀ Δ s tr i r x y = α*ghostRaw i₁ Γ s τ i r x y +
      ((-1:ℝ)^i*μ*(value c s)^r)*evalReps c i x*evalReps c i y := by
  let p := (form s)^r*x.val*y.val
  have hom : p.IsHomogeneous d := by
    have h := (form_hom s).pow r
    simp only [one_mul] at h
    rw [show d=r+i+i by omega]
    exact (h.mul ((mem_homogeneousSubmodule _ _).mp x.property)).mul
      ((mem_homogeneousSubmodule _ _).mp y.property)
  have fct := factor p hom
  have ev : aeval c p=(value c s)^r*evalReps c i x*evalReps c i y := by
    dsimp only [p]
    rw [map_mul,map_mul,map_pow,eval_form]
    rfl
  rw [ev] at fct
  rw [ghostRaw_poly,ghostRaw_poly]
  change (-1:ℝ)^i*ambientTrace i₀ Δ tr p=α*((-1:ℝ)^i*ambientTrace i₁ Γ τ p)+_
  calc
    _ = (-1:ℝ)^i*((ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p)+α*ambientTrace i₁ Γ τ p) := by ring
    _ = _ := by rw [fct];ring

/-- Indices do not depend on the positive choice of physical calibration. -/
theorem positive_scale_inertia {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : E→ₗ[ℝ] E→ₗ[ℝ] ℝ) (α : ℝ) (hp : 0<α) :
    pos (α • B)=pos B ∧ neg (α • B)=neg B := by
  let q := Real.sqrt α
  have qp : 0<q := Real.sqrt_pos.mpr hp
  let k := q • (LinearMap.id : E→ₗ[ℝ] E)
  have onto : Function.Surjective k := fun x=>⟨q⁻¹ • x,by
    change q • (q⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ qp.ne',one_smul]⟩
  apply indices (B:=α • B) (C:=B) onto
  intro x
  change α*(B x x) = B (q • x) (q • x)
  have e : B (q • x) = q • B x := B.map_smul q x
  rw [e,LinearMap.smul_apply,(B x).map_smul]
  change α*(B x x) = q*(q*(B x x))
  rw [←mul_assoc,←sq,Real.sq_sqrt hp.le]

#print axioms rank_one_raw
#print axioms positive_scale_inertia
end KiwiLean.R420.Wall
