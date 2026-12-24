module

public import KiwiLean.R420.Parameters
public import KiwiLean.P26a.StarIdeal

public section

/-! # Infinitesimal rescaling of a column

Differentiate the coefficient of each monomial and add the Euler
derivative in one vertex. A simultaneous inverse rescaling of the
corresponding parameter column fixes each row. This gives independent
variations of the sum of variables in the actual generic quotient.
-/
noncomputable section
namespace KiwiLean.R420.Column
open MvPolynomial P26a.FaceRing P26a.PencilBridge
set_option autoImplicit false

variable {V F K : Type*} [Field F] [Field K] [Algebra F K]
  (D : Derivation F K K) (i : V)

@[expose] def delta : MvPolynomial V K →+ MvPolynomial V K where
  toFun p := ⟨p.coeff.mapRange D (map_zero D) +
    (X i * pderiv i p).coeff⟩
  map_zero' := by simp
  map_add' p q := by
    ext m
    simp [mul_add]
    abel

theorem coeff_delta (p : MvPolynomial V K) (m : V →₀ ℕ) :
    (delta D i p).coeff m = D (p.coeff m) + (X i * pderiv i p).coeff m := by
  simp [delta]

theorem leibniz (p q : MvPolynomial V K) :
    delta D i (p*q) = delta D i p * q + p * delta D i q := by
  classical
  ext m
  rw [coeff_delta,pderiv_mul,mul_add,← mul_assoc,mul_left_comm (X i) p]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_mul,coeff_delta,map_sum,D.leibniz,smul_eq_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem on_X [DecidableEq V] (v : V) :
    delta D i (X v) = if i = v then X v else 0 := by
  ext m
  by_cases e : i = v
  · subst v
    rw [ite_eq_left rfl,coeff_delta,pderiv_X_self,mul_one,coeff_X]
    split <;> simp
  rw [ite_eq_right e,coeff_delta,pderiv_X_of_ne (Ne.symm e),mul_zero,coeff_X]
  split <;> simp

theorem on_C (c : K) : delta D i (C c) = C (D c) := by
  classical
  ext m
  rw [coeff_delta,pderiv_C,mul_zero,coeff_C,coeff_C]
  split <;> simp

theorem on_form [Fintype V] (x : V → K)
    (hi : D (x i) = -(x i)) (hz : ∀ j, j ≠ i → D (x j) = 0) :
    delta D i (form x) = 0 := by
  classical
  rw [form,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← C_mul',leibniz,on_C,on_X]
  by_cases e : j = i
  · subst j
    simp [hi]
  simp [hz j e,Ne.symm e]

theorem support_delta {p : MvPolynomial V K} {m : V →₀ ℕ}
    (hm : p.coeff m = 0) : (delta D i p).coeff m = 0 := by
  classical
  rw [coeff_delta,hm,map_zero,zero_add,coeff_X_mul']
  split
  · rename_i h
    have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    rw [coeff_pderiv,tsub_add_cancel_of_le le,hm,zero_mul]
  · rfl

theorem homogeneous {p : MvPolynomial V K} {n : ℕ} (h : p.IsHomogeneous n) :
    (delta D i p).IsHomogeneous n := by
  intro m hm
  exact h fun hz => hm (support_delta D i hz)

variable [Fintype V] {d : ℕ} {θ : Fin d → V → K}

theorem preserves (Δ : Complex V) (fixed : ∀ j, delta D i (form (θ j)) = 0)
    {p : MvPolynomial V K} (h : p ∈ Δ.reduced θ) : delta D i p ∈ Δ.reduced θ := by
  classical
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial V K)).mp hb
  rw [map_add,map_sum]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    rw [← Stars.ideal_empty] at ha ⊢
    intro m hm
    exact support_delta D i (ha m hm)
  apply Submodule.sum_mem
  intro j _
  rw [smul_eq_mul,leibniz,fixed,mul_zero,add_zero]
  exact Submodule.mem_sup_right ((Ideal.span _).mul_mem_left _
    (Ideal.subset_span (Set.mem_range_self j)))

theorem generic (d : ℕ) (F : Type*) [Field F] (i : V) :
    ∃ D : Derivation F (Functions d V F) (Functions d V F),
      ∀ j, delta D i (form (parameters d V F j)) = 0 := by
  classical
  let e : Derivation F (MvPolynomial (Fin d × V) F) (MvPolynomial (Fin d × V) F) :=
    mkDerivation F (fun a : Fin d × V => if a.2 = i then -X a else 0)
  refine ⟨Fractions.extend _ e,fun j => on_form _ i _ ?_ ?_⟩
  · simp [parameters,Fractions.extend_apply,e]
  intro v hv
  simp [parameters,Fractions.extend_apply,e,hv]

#print axioms generic
#print axioms preserves
end KiwiLean.R420.Column
