module

public import KiwiLean.P26a.ExtendSpaces

public section

/-!
# Scalar extension of the face ideal and the parameter ideal

The ideal of nonfaces and linear parameters extends by mapping its
generators. Membership after changing coefficients can equally be
checked in the tensor product of its underlying vector space.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

open TensorProduct MvPolynomial FaceRing

variable {F L V : Type*} [Field F] [Field L] [Algebra F L]

theorem ideal_change (I : Ideal (MvPolynomial V F)) (p : MvPolynomial V L) :
    p ∈ Ideal.map (MvPolynomial.map (algebraMap F L)) I ↔
      (algebraTensorAlgEquiv F L).symm p ∈ (I.restrictScalars F).baseChange L := by
  let e := algebraTensorAlgEquiv (σ := V) F L
  let J := Ideal.map (MvPolynomial.map (algebraMap F L)) I
  constructor
  · intro hp
    unfold Ideal.map Ideal.span at hp
    induction hp using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul]
      refine mul_mem (U := ⊤) (fun b _ c hc => I.mul_mem_left b hc) ?_ hx
      rw [Submodule.baseChange_top]
      exact Submodule.mem_top
    | mem p hp =>
      obtain ⟨q, hq, rfl⟩ := hp
      rw [algebraTensorAlgEquiv_symm_map]
      exact Submodule.tmul_mem_baseChange_of_mem _ hq
  · intro hp
    have le : (I.restrictScalars F).baseChange L ≤
        (J.restrictScalars L).comap e.toLinearMap := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      change algebraTensorAlgEquiv F L ((1 : L) ⊗ₜ[F] q) ∈ J
      rw [algebraTensorAlgEquiv_tmul, one_smul]
      exact Ideal.mem_map_of_mem _ hq
    have mem : e (e.symm p) ∈ J := le hp
    rwa [AlgEquiv.apply_symm_apply] at mem

variable (L) [Fintype V] {d : ℕ}

theorem form_map (f : V → F) : MvPolynomial.map (algebraMap F L) (form f) =
    form (fun v => algebraMap F L (f v)) := by
  simp only [form, map_sum, ← C_mul', map_mul, map_C, map_X]

theorem reduced_map (Δ : Complex V) (θ : Fin d → V → F) :
    Ideal.map (MvPolynomial.map (algebraMap F L)) (Δ.reduced θ) =
      Δ.reduced (fun i v => algebraMap F L (θ i v)) := by
  rw [Complex.reduced, Complex.reduced, Complex.ideal, Complex.ideal, Ideal.map_sup,
    Ideal.map_span, Ideal.map_span]
  congr 2
  · ext p
    constructor
    · rintro ⟨_, ⟨s, bad, rfl⟩, rfl⟩
      exact ⟨s, bad, by simp only [mon, map_prod, map_X]⟩
    · rintro ⟨s, bad, rfl⟩
      exact ⟨mon F s, ⟨s, bad, rfl⟩, by simp only [mon, map_prod, map_X]⟩
  · rw [← Set.range_comp]
    simp only [Function.comp_def, form_map]

#print axioms ideal_change
#print axioms reduced_map

end KiwiLean.P26a.Extension
