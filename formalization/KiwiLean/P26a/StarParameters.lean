module

public import KiwiLean.P26a.StarExact

public section

/-!
# Adjoining a parameter on each star

A homogeneous polynomial in the enlarged ideal can be written modulo
the previous ideal as the new form times a homogeneous polynomial of
one lower degree. In degree zero adjoining the form changes nothing.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {n m : ℕ}

@[expose] noncomputable def reduced (Δ : Complex V) (s : Finset V) (θ : Fin n → V → F) :
    Ideal (MvPolynomial V F) :=
  ideal Δ F s ⊔ Ideal.span (Set.range fun i => form (θ i))

@[expose] def tail (θ : Fin (n+1) → V → F) (i : Fin n) : V → F := θ i.succ

@[expose] def Regular (Δ : Complex V) (s : Finset V) :
    (n : ℕ) → (Fin n → V → F) → Prop
  | 0, _ => True
  | n+1, θ => Regular Δ s n (tail θ) ∧
    ∀ x, form (θ 0) * x ∈ reduced Δ s (tail θ) → x ∈ reduced Δ s (tail θ)

variable {Δ : Complex V} {s : Finset V} {θ : Fin (n+1) → V → F}

theorem reduced_empty (θ : Fin n → V → F) : reduced Δ ∅ θ = Δ.reduced θ := by
  rw [reduced, ideal_empty, Complex.reduced]

theorem regular_empty {θ : Fin n → V → F} (h : Regular Δ ∅ n θ) : Δ.Regular n θ := by
  induction n with
  | zero => rw [Complex.Regular]; trivial
  | succ k ih =>
    rw [Regular] at h
    rw [Complex.Regular]
    simp only [reduced_empty] at h
    exact ⟨ih h.1,h.2⟩

theorem reduced_zero (θ : Fin 0 → V → F) : reduced Δ s θ = ideal Δ F s := by
  simp [reduced]

theorem step : reduced Δ s θ = reduced Δ s (tail θ) ⊔ Ideal.span {form (θ 0)} := by
  rw [reduced, reduced, sup_assoc, ← Ideal.span_union]
  have eq : Set.range (fun i => form (θ i)) =
      Set.range (fun i => form (tail θ i)) ∪ {form (θ 0)} := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inr rfl
      | succ i => exact Or.inl ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | he)
      · exact ⟨i.succ,rfl⟩
      · exact ⟨0,he.symm⟩
  rw [eq]

theorem reduced_le : reduced Δ s (tail θ) ≤ reduced Δ s θ := by
  rw [step]; exact le_sup_left

theorem multiple (x : MvPolynomial V F) : form (θ 0) * x ∈ reduced Δ s θ := by
  rw [step]
  exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

theorem remove {p : MvPolynomial V F} (h : p ∈ reduced Δ s θ) :
    ∃ x, p - form (θ 0) * x ∈ reduced Δ s (tail θ) := by
  rw [step] at h
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨x,by rw [add_sub_cancel_right]; exact hy⟩

attribute [local instance] MvPolynomial.gradedAlgebra

theorem graded_reduced {θ : Fin n → V → F} {p : MvPolynomial V F}
    (h : p ∈ reduced Δ s θ) (m : ℕ) : homogeneousComponent m p ∈ reduced Δ s θ := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  apply Submodule.mem_sup.mpr
  have graded_forms : (Ideal.span (Set.range fun i => form (θ i))).IsHomogeneous
      (homogeneousSubmodule V F) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨1,form_hom _⟩
  exact ⟨_,graded s x hx m,_,homogeneousComponent_mem_of_mem graded_forms hy m,rfl⟩

omit [DecidableEq V] in
private theorem component_mul (a : V → F) (x : MvPolynomial V F) (m : ℕ) :
    homogeneousComponent (m+1) (form a * x) = form a * homogeneousComponent m x := by
  rw [← sum_homogeneousComponent x, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hom : form a * homogeneousComponent i x ∈ homogeneousSubmodule V F (1+i) :=
    (form_hom a).mul (homogeneousComponent_isHomogeneous _ _)
  rw [homogeneousComponent_of_mem hom, homogeneousComponent_of_mem (homogeneousComponent_mem i x)]
  by_cases e : m = i
  · rw [ite_eq_left e, ite_eq_left (by omega)]
  · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]

theorem remove_pure {p : MvPolynomial V F} (hom : p.IsHomogeneous (m+1))
    (h : p ∈ reduced Δ s θ) :
    ∃ x : MvPolynomial V F, x.IsHomogeneous m ∧ p - form (θ 0) * x ∈ reduced Δ s (tail θ) := by
  obtain ⟨x,hx⟩ := remove h
  refine ⟨homogeneousComponent m x, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have eq := graded_reduced hx (m+1)
  rwa [map_sub, homogeneousComponent_eq_self hom, component_mul] at eq

theorem remove_constant {p : MvPolynomial V F} (hom : p.IsHomogeneous 0)
    (h : p ∈ reduced Δ s θ) : p ∈ reduced Δ s (tail θ) := by
  obtain ⟨x,hx⟩ := remove h
  have eq := graded_reduced hx 0
  rw [map_sub, homogeneousComponent_eq_self hom] at eq
  have zero : homogeneousComponent 0 (form (θ 0) * x) = 0 := by
    rw [← sum_homogeneousComponent x, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : form (θ 0) * homogeneousComponent i x ∈ homogeneousSubmodule V F (1+i) :=
      (form_hom _).mul (homogeneousComponent_isHomogeneous _ _)
    rw [homogeneousComponent_of_mem hi, ite_eq_right (by omega)]
  rwa [zero, sub_zero] at eq

#print axioms remove_pure
#print axioms remove_constant

end KiwiLean.P26a.FaceRing.Stars
