module

public import KiwiLean.R420.Stress
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

public section

/-! # Labeled affine reconstruction from the degree-one stress space -/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial P26a.FaceRing Module
set_option autoImplicit false

variable {V K E : Type*} [Field K] [Fintype V] {d : ℕ}

theorem pderiv_form (x : V → K) (i : V) :
    pderiv i (form x) = C (x i) := by
  classical
  rw [form,map_sum,Finset.sum_eq_single i]
  · rw [Derivation.map_smul,pderiv_X_self,C_eq_smul_one]
  · intro j _ h
    rw [Derivation.map_smul,pderiv_X_of_ne h,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem form_exists {f : MvPolynomial V K} (h : f.IsHomogeneous 1) :
    ∃ x : V → K, form x = f := by
  rw [← mem_homogeneousSubmodule,homogeneousSubmodule_one_eq_span_X] at h
  exact (Submodule.mem_span_range_iff_exists_fun K).mp h

variable (Δ : Complex V) (p : V → Fin d → K)

theorem form_faces (x : V → K) : ∀ m ∈ (form x).support, Δ.face m.support := by
  classical
  intro m hm
  have hd : m ∈ {d : V →₀ ℕ | Finsupp.degree d = 1} :=
    by_contra fun h => (mem_support_iff.mp hm) ((form_hom x).coeff_eq_zero h)
  rw [← Finsupp.range_single_one] at hd
  obtain ⟨i,rfl⟩ := hd
  rw [Finsupp.support_single _ one_ne_zero]
  exact Δ.vertex _

variable [CharZero K]

theorem form_affine (x : V → K) :
    form x ∈ affine Δ p 1 ↔ (∑ i, x i) = 0 ∧ (∑ i, x i • p i) = 0 := by
  rw [affine_iff,and_iff_right (form_hom x),and_iff_right (form_faces Δ x)]
  simp only [pderiv_form,← map_sum,C_eq_zero]
  apply and_congr_right
  intro _
  rw [funext_iff]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  have eq (i : V) (j : Fin d) : p i j • (C (x i) : MvPolynomial V K) = C (x i * p i j) := by
    rw [mul_comm,map_mul,C_mul']
  simp only [eq,← map_sum,C_eq_zero]

omit [Fintype V] [CharZero K] in
private theorem extend {W : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (f g : W →ₗ[K] E) (h : f.ker = g.ker) :
    ∃ e : E ≃ₗ[K] E, ∀ x, e (f x) = g x := by
  let a := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans g.quotKerEquivRange)
  obtain ⟨U,hu⟩ := f.range.exists_isCompl
  obtain ⟨T,ht⟩ := g.range.exists_isCompl
  have eq : finrank K U = finrank K T := by
    have d := Submodule.finrank_add_eq_of_isCompl hu
    rw [a.finrank_eq] at d
    exact Nat.add_left_cancel (d.trans (Submodule.finrank_add_eq_of_isCompl ht).symm)
  let b := LinearEquiv.ofFinrankEq (R:=K) U T eq
  refine ⟨(f.range.prodEquivOfIsCompl U hu).symm.trans
    ((a.prodCongr b).trans (g.range.prodEquivOfIsCompl T ht)),fun x => ?_⟩
  rw [← f.quotKerEquivRange_apply_mk x,LinearEquiv.trans_apply,
    Submodule.prodEquivOfIsCompl_symm_apply_left,LinearEquiv.trans_apply]
  change ((a (f.quotKerEquivRange (Submodule.Quotient.mk x))) : E) + (b 0 : E) = g x
  rw [map_zero,Submodule.coe_zero,add_zero]
  simp only [a,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact g.quotKerEquivRange_apply_mk x

private theorem centered [DecidableEq V] (i : V) (x : V → K) :
    x ∈ (Fintype.linearCombination K (fun j => p j - p i)).ker ↔
      form (x - Pi.single i (∑ j, x j)) ∈ affine Δ p 1 := by
  rw [form_affine,LinearMap.mem_ker,Fintype.linearCombination_apply]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_self,true_and,sub_smul,smul_sub,
    ← Finset.sum_smul]

variable {Δ p} {Γ : Complex V} {q : V → Fin d → K}

theorem equiv_of_affine (h : affine Δ p 1 = affine Γ q 1) :
    ∃ e : (Fin d → K) ≃ᵃ[K] (Fin d → K), ∀ i, e (p i) = q i := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hv => exact ⟨AffineEquiv.refl K _,fun i => (hv.false i).elim⟩
  | inr hv =>
    obtain ⟨i⟩ := hv
    have eq : (Fintype.linearCombination K (fun j => p j - p i)).ker =
        (Fintype.linearCombination K (fun j => q j - q i)).ker := by
      ext x
      rw [centered Δ,centered Γ,h]
    obtain ⟨e,he⟩ := extend _ _ eq
    refine ⟨AffineEquiv.ofLinearEquiv e (p i) (q i),fun j => ?_⟩
    have g := he (Pi.single j 1)
    simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul] at g
    change e (p j - p i) + q i = q j
    rw [map_sub,g,sub_add_cancel]

theorem reconstruct {m : ℕ} (a : Detects (Δ.reduced (augmented p)) m)
    (b : Detects (Γ.reduced (augmented q)) m)
    (h : affine Δ p (m+1) = affine Γ q (m+1)) :
    ∃ e : (Fin d → K) ≃ᵃ[K] (Fin d → K), ∀ i, e (p i) = q i := by
  apply equiv_of_affine (Δ:=Δ) (Γ:=Γ)
  rw [(affine_recovery_iff Δ p m).mpr a,(affine_recovery_iff Γ q m).mpr b,h]

#print axioms form_affine
#print axioms reconstruct
end KiwiLean.R420
