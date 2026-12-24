module

public import KiwiLean.R420.Primitive

/-! # The sum over omitted factors descends to the face ring -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V K : Type*} [Field K] [Fintype V] {d k : ℕ}
    {Δ : P26a.FaceRing.Complex V} {θ : Fin d → V → K}

local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "π" => Canonical.project Δ θ
local notation "v" => vertex Δ θ

@[expose] def omitted (F : A →ₗ[K] A) : MvPolynomial V K →ₗ[K] A where
  toFun p := ∑ i, v i * F (π (pderiv i p))
  map_add' p q := by simp only [map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Derivation.map_smul,map_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

theorem omitted_form (F : A →ₗ[K] A) (y : V → K) (p : MvPolynomial V K) :
    omitted F (form y * p) =
      π (form y) * F (π p) + ∑ i, v i * F (π (form y) * π (pderiv i p)) := by
  change (∑ i, v i * F (π (pderiv i (form y * p)))) = _
  simp only [pderiv_mul,pderiv_form,C_mul',map_add,map_smul,map_mul,mul_add,
    Finset.sum_add_distrib,mul_smul_comm]
  congr 1
  simp only [form,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,vertex]

theorem parameters_zero (F : A →ₗ[K] A) {p : MvPolynomial V K}
    (mem : p ∈ Ideal.span (Set.range fun i => form (θ i))) : omitted F p = 0 := by
  suffices h : ∀ q, omitted F (p*q) = 0 by simpa using h 1
  unfold Ideal.span at mem
  induction mem using Submodule.span_induction with
  | zero => simp
  | add p q _ _ a b => intro t; rw [add_mul,map_add,a,b,add_zero]
  | smul a p _ h =>
    intro t
    rw [smul_eq_mul,mul_comm a,mul_assoc]
    exact h _
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    intro q
    have z : π (form (θ i)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
    simp [omitted_form,z]

omit [Fintype V] in
theorem log_stable [DecidableEq V] {p : MvPolynomial V K}
    (hp : p ∈ Δ.ideal K) (i : V) : X i * pderiv i p ∈ Δ.ideal K := by
  rw [← Stars.ideal_empty] at hp ⊢
  intro m hm
  rw [coeff_X_mul']
  split
  · rename_i h
    have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    rw [coeff_pderiv,tsub_add_cancel_of_le le,hp m hm,zero_mul]
  rfl

/-- Injectivity of multiplication by ℓ on each vertex image in the middle degree. -/
@[expose] def Links (Δ : P26a.FaceRing.Complex V) (θ : Fin d → V → K)
    (k : ℕ) (l : Canonical.Ring Δ θ) : Prop :=
  ∀ i, ∀ b ∈ linear Δ θ ^ (k+1), l * (vertex Δ θ i * b) = 0 → vertex Δ θ i * b = 0

variable {l x : Canonical.Ring Δ θ} {F : Canonical.Ring Δ θ →ₗ[K] Canonical.Ring Δ θ}
    (f : Action (linear Δ θ) k l x F)
    (links : Links Δ θ k l)

attribute [local instance] MvPolynomial.gradedAlgebra

include f links in
theorem descends [DecidableEq V] {p : MvPolynomial V K} (hp : p.IsHomogeneous (k+2))
    (zero : π p = 0) : omitted F p = 0 := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (show p ∈ Δ.reduced θ from
    Ideal.Quotient.eq_zero_iff_mem.mp zero)
  let a' := homogeneousComponent (k+2) a
  have ha' : a' ∈ Δ.ideal K := by
    rw [← Stars.ideal_empty] at ha ⊢
    exact Stars.graded _ _ ha _
  have hb' : p - a' ∈ Ideal.span (Set.range fun i => form (θ i)) := by
    have hb0 : b = p-a := by rw [← e,add_sub_cancel_left]
    rw [hb0] at hb
    have g : (Ideal.span (Set.range fun i => form (θ i))).IsHomogeneous
        (homogeneousSubmodule V K) := by
      apply Ideal.homogeneous_span
      rintro _ ⟨i,rfl⟩
      exact ⟨1,(mem_homogeneousSubmodule _ _).mpr (form_hom _)⟩
    have w := homogeneousComponent_mem_of_mem g hb (k+2)
    rwa [map_sub,homogeneousComponent_eq_self hp] at w
  have w := parameters_zero F hb'
  rw [map_sub,sub_eq_zero] at w
  rw [w]
  change (∑ i, v i * F (π (pderiv i a'))) = 0
  apply Finset.sum_eq_zero
  intro i _
  have deg : π (pderiv i a') ∈ U^(k+1) := by
    rw [← component]
    have pure : a'.IsHomogeneous (k+2) := (mem_homogeneousSubmodule _ _).mp
      (homogeneousComponent_mem _ _)
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr pure.pderiv,rfl⟩
  have z : v i * π (pderiv i a') = 0 := by
    rw [vertex,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (log_stable ha' i))
  apply links _ _ (f.degree _ deg)
  rw [mul_left_comm,f.rep _ deg,mul_left_comm _ x,z,mul_zero]

#print axioms descends
end KiwiLean.R420.Natural
