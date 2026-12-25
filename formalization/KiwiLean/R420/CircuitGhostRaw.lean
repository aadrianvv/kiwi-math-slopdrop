import KiwiLean.R420.CircuitGhostNormalization
import KiwiLean.R420.RawInertia

/-! # Exact common middle pairing on a fixed ambient homogeneous space

Killing ghost variables surjects in *each fixed degree*, so neither
nonzero inertia count is changed. Equality of the physical wall traces
on wall multiples gives equality of the actual pullback pairings. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature MvPolynomial
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ

def ghostRaw {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (t : V→ℝ) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (i r : ℕ) :
    Reps V i→ₗ[ℝ] Reps V i→ₗ[ℝ] ℝ :=
  (rawSigned Δ (rowOn θ f) (t ∘ f) tr i r).compl₁₂ (ghostDegree inj i) (ghostDegree inj i)

theorem ghostRaw_indices {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (t : V→ℝ) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (i r : ℕ) :
    pos (ghostRaw inj Δ t tr i r)=pos (rawSigned Δ (rowOn θ f) (t∘f) tr i r) ∧
    neg (ghostRaw inj Δ t tr i r)=neg (rawSigned Δ (rowOn θ f) (t∘f) tr i r) := by
  let _ := finite_reps V i
  let _ := finite_reps W i
  exact indices (ghostDegree_onto inj i) (fun _ => rfl)

theorem ghostRaw_poly {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (t : V→ℝ) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (i r : ℕ) (x y : Reps V i) :
    ghostRaw inj Δ t tr i r x y=(-1:ℝ)^i * ambientTrace inj Δ tr ((form t)^r*x.val*y.val) := by
  change rawSigned Δ (rowOn θ f) (t∘f) tr i r (ghostDegree inj i x) (ghostDegree inj i y)=_
  rw [raw_poly]
  change _=(-1:ℝ)^i*tr (Canonical.project Δ (rowOn θ f) (killCompl inj ((form t)^r*x.val*y.val)))
  rw [map_mul (killCompl inj),map_mul (killCompl inj),map_pow (killCompl inj),show killCompl inj (form t)=form (t∘f) from ghost_support_form inj t]
  rfl

theorem ghostRaw_common {f : W→V} {g : U→V} {i r : ℕ}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (t : V→ℝ)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (c : ℝ) (size : i+i+(r+1)=d) (trace : ∀{k : ℕ},k+1=d → ∀p : M,p.IsHomogeneous k →
      ambientTrace i₀ Δ tr (Anchored.linear t*p)=c*ambientTrace i₁ Γ τ (Anchored.linear t*p)) :
    ghostRaw i₀ Δ t tr i (r+1)= c • ghostRaw i₁ Γ t τ i (r+1) := by
  ext x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,ghostRaw_poly,ghostRaw_poly]
  let q := (form t)^r*x.val*y.val
  have hom : q.IsHomogeneous (r+i+i) := by
    have h := (form_hom t).pow r
    simp only [one_mul] at h
    exact (h.mul ((mem_homogeneousSubmodule _ _).mp x.property)).mul
      ((mem_homogeneousSubmodule _ _).mp y.property)
  have e := trace (by omega : (r+i+i)+1=d) q hom
  rw [show (form t)^(r+1)*x.val*y.val=Anchored.linear t*q by dsimp [q,Anchored.linear,form]; rw [pow_succ']; ac_rfl,e,mul_left_comm]

#print axioms ghostRaw_indices
#print axioms ghostRaw_common
end KiwiLean.R420.Wall
