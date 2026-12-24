module

public import KiwiLean.R420.InertiaHR
public import KiwiLean.R420.InertiaUpdate

public section

/-! # Signed pairings on a fixed space of polynomial representatives

The representative space depends only on the vertex set and the
degree. Its pairing is polynomial in the support coefficients, and
its nonzero inertia agrees with that of the smooth quotient.
-/
noncomputable section
namespace KiwiLean.R420.Signature
open Module P26a.FaceRing P26a.FaceRing.Canonical Origin MvPolynomial
set_option autoImplicit false

variable {V A : Type*} [Fintype V] [CommRing A] [Algebra ℝ A]
    {d i r : ℕ} (Δ : Complex V) (θ : Fin d → V → ℝ)

theorem power_continuous (v : V → A) (f : A →ₗ[ℝ] ℝ) (n : ℕ) (a : A) :
    Continuous (fun t : V → ℝ => f ((∑ j, t j • v j)^n * a)) := by
  induction n generalizing a with
  | zero => simp; exact continuous_const
  | succ n ih =>
    have eq (t : V → ℝ) : f ((∑ j, t j • v j)^(n+1)*a) =
        ∑ j, t j * f ((∑ j, t j • v j)^n * (v j*a)) := by
      rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
    simp_rw [eq]
    exact continuous_finsetSum _ (fun j _ => (continuous_apply j).mul (ih _))

abbrev Reps (V : Type*) (i : ℕ) := ↥(homogeneousSubmodule V ℝ i)

theorem finite_reps (V : Type*) [Fintype V] (i : ℕ) : FiniteDimensional ℝ (Reps V i) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg V ℝ i)

local notation "U" => linear Δ θ
local notation "Q" => Canonical.project Δ θ

@[expose] def projectReps (i : ℕ) : Reps V i →ₗ[ℝ] Grade U i :=
  ((Q).toLinearMap.comp (homogeneousSubmodule V ℝ i).subtype).codRestrict _ (fun p => by
    rw [← component]
    exact ⟨_,p.property,rfl⟩)

theorem reps_onto (i : ℕ) : Function.Surjective (projectReps Δ θ i) := by
  rintro ⟨p,hp⟩
  rw [← component] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  exact ⟨⟨x,hx⟩,rfl⟩

@[expose] def rawSigned (t : V → ℝ) (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) (i r : ℕ) :
    Reps V i →ₗ[ℝ] Reps V i →ₗ[ℝ] ℝ :=
  (signed U (descend Δ θ t) tr i r).compl₁₂ (projectReps Δ θ i) (projectReps Δ θ i)

variable {Δ θ} {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} {t : V → ℝ}

theorem raw_apply (x y : Reps V i) :
    rawSigned Δ θ t tr i r x y = (-1:ℝ)^i * tr (descend Δ θ t ^ r * Q x.val * Q y.val) := rfl

theorem raw_poly (x y : Reps V i) :
    rawSigned Δ θ t tr i r x y = (-1:ℝ)^i * tr (Q ((form t)^r * x.val * y.val)) := by
  rw [raw_apply,map_mul (Q),map_mul (Q),map_pow (Q)]
  rfl

theorem raw_symm (x y : Reps V i) :
    rawSigned Δ θ t tr i r x y = rawSigned Δ θ t tr i r y x :=
  signed_symm (projectReps Δ θ i x) (projectReps Δ θ i y)

theorem raw_continuous (x y : Reps V i) :
    Continuous (fun s => rawSigned Δ θ s tr i r x y) := by
  have eq (s : V → ℝ) : descend Δ θ s = ∑ j, s j • vertex Δ θ j := by
    change Q (form s) = _
    rw [form,map_sum]
    simp only [map_smul,vertex]
  simp_rw [raw_apply,eq,mul_assoc]
  exact continuous_const.mul (power_continuous (vertex Δ θ) tr _ _)

variable (inter : Interpolates Δ θ)
include inter

theorem raw_indices :
    pos (rawSigned Δ θ t tr i r) = pos (signed U (descend Δ θ t) tr i r) ∧
    neg (rawSigned Δ θ t tr i r) = neg (signed U (descend Δ θ t) tr i r) := by
  let _ := Canonical.finite inter
  let _ := finite_reps V i
  exact indices (reps_onto Δ θ i) (fun _ => rfl)

theorem raw_rank (soc : Socle U d tr) (size : i+i+r=d)
    (reg : Regular (U ^ i) (descend Δ θ t ^ r)) :
    finrank ℝ (rawSigned Δ θ t tr i r).range = finrank ℝ (Grade U i) := by
  let _ := Canonical.finite inter
  let _ := finite_reps V i
  rw [← sum raw_symm,(raw_indices inter).1,(raw_indices inter).2,sum signed_symm]
  exact signed_rank soc (Section.form_linear _) size reg

theorem transfer_support {s : Set (V → ℝ)} {a b : V → ℝ}
    (soc : Socle U d tr) (size : i+i+r=d) (conn : IsPreconnected s)
    (reg : ∀ t ∈ s, Regular (U ^ i) (descend Δ θ t ^ r))
    (ha : a ∈ s) (hb : b ∈ s) :
    Inertia (rawSigned Δ θ b tr i r)
      (pos (rawSigned Δ θ a tr i r)) (neg (rawSigned Δ θ a tr i r)) := by
  let _ := finite_reps V i
  exact Inertia.transfer (A:=fun u => rawSigned Δ θ u tr i r)
    (own _) conn (fun x y => (raw_continuous x y).continuousOn)
    (fun _ _ => raw_symm) (fun u hu => raw_rank inter soc size (reg u hu)) ha hb


theorem raw_primitive_iff (soc : Socle U d tr) (size : (i+1)+(i+1)+r=d)
    (this_reg : Regular (U ^ (i+1)) (descend Δ θ t ^ r))
    (prev_reg : Regular (U ^ i) (descend Δ θ t ^ (r+2))) :
    (∀ a ∈ U ^ (i+1), descend Δ θ t ^ (r+1)*a=0 → a ≠ 0 →
      0 < (-1:ℝ)^(i+1) * tr (descend Δ θ t ^ r*a*a)) ↔
      neg (rawSigned Δ θ t tr (i+1) r) = pos (rawSigned Δ θ t tr i (r+2)) := by
  let _ := Canonical.finite inter
  rw [(raw_indices inter).2,(raw_indices inter).1]
  exact signed_iff soc (Section.form_linear _) size this_reg prev_reg

#print axioms transfer_support
#print axioms raw_indices
#print axioms raw_primitive_iff
end KiwiLean.R420.Signature
