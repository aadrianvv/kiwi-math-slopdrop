module

public import KiwiLean.R420.PositiveTrace

public section

/-! # Counting the homogeneous ring and the evaluation filtration

Complementary restriction pairings are triangular in the facet order.
Evaluation of the restriction monomials at the samples is triangular
in the reverse order. Thus each degree can be counted in either model.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

theorem triangular {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (h : I → ℝ) (x : I → E) (y : I → Dual ℝ E)
    (diag : ∀ i, y i (x i) ≠ 0)
    (upper : ∀ i j, i ≠ j → h i ≤ h j → y j (x i) = 0) : LinearIndependent ℝ x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c eq a
  by_contra ne
  let L := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image L h ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  have z := congrArg (y j) eq
  rw [map_sum,map_zero,Finset.sum_eq_single j] at z
  · rw [map_smul,smul_eq_mul] at z
    exact mul_ne_zero (Finset.mem_filter.mp hj).2 (diag _) z
  · intro i _ ne
    rw [map_smul]
    by_cases ci : c i = 0
    · rw [ci,zero_smul]
    rw [upper i j ne (top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ci⟩)),smul_zero]
  simp

theorem mon_degree {V : Type*} (s : Finset V) : (mon ℝ s).IsHomogeneous s.card := by
  have h := IsHomogeneous.prod s X (fun _ => 1) (fun v _ => isHomogeneous_X ℝ v)
  simp at h
  exact h

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {Δ : Complex V}
    {θ : Fin d → V → ℝ}
    (S : Shell Δ d) (P : Samples Δ θ) (interp : Interpolates Δ θ)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ} (t : PositiveTrace Δ θ tr)
local notation "F" => Facet Δ d
local notation "U" => linear Δ θ
local notation "m" => square Δ θ

namespace Shell

include t in
theorem restriction_independent {I : Type*} [Fintype I]
    (s : I → F) (inj : Function.Injective s) :
    LinearIndependent ℝ (fun i => m (S.R (s i))) := by
  apply triangular (fun i => S.height (s i)) _
    (fun j => tr.comp (LinearMap.mul ℝ _ (m (S.C (s j)))))
  · intro i
    change tr (m (S.C (s i)) * m (S.R (s i))) ≠ 0
    rw [mul_comm,S.diagonal]
    exact (t.2 _).ne'
  intro i j ne le
  change tr (m (S.C (s j)) * m (S.R (s i))) = 0
  rw [mul_comm,S.upper (inj.ne ne) le,map_zero]

variable [Fintype (Facet Δ d)]

@[expose] def level (k : ℕ) := Finset.univ.filter fun s : F => (S.R s).card = k

include interp t in
theorem level_card (k : ℕ) : (S.level k).card = finrank ℝ (U ^ k : Submodule ℝ _) := by
  let x (s : S.level k) := m (S.R s.val)
  have size (s : S.level k) := (Finset.mem_filter.mp s.property).2
  have eq : Submodule.span ℝ (Set.range x) = U ^ k := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ((S.span interp k).trans ?_)
    · rintro _ ⟨s,rfl⟩
      rw [← component,← size s]
      refine ⟨_,(mem_homogeneousSubmodule _ _).mpr (mon_degree _),?_⟩
      rw [AlgHom.toLinearMap_apply,mon,map_prod]
      rfl
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    rw [gen]
    split
    · rename_i h
      exact Submodule.subset_span ⟨⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    exact Submodule.zero_mem _
  have indep : LinearIndependent ℝ x := S.restriction_independent t _ Subtype.val_injective
  rw [← eq,finrank_span_eq_card indep,Fintype.card_coe]

theorem eval_basis : LinearIndependent ℝ (fun s : F => P.values (mon ℝ (S.R s))) := by
  apply triangular S.height _ (fun j => LinearMap.proj j)
  · intro s
    change P.values (mon ℝ (S.R s)) s ≠ 0
    rw [Samples.mon_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => (P.support _ _).mpr (S.sub _ hi)
  intro s u ne le
  change P.values (mon ℝ (S.R s)) u = 0
  rw [Samples.mon_apply]
  obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp
    (show ¬ S.R s ⊆ u.val from fun h => (S.high _ _ h ne.symm).not_ge le)
  exact Finset.prod_eq_zero hi (not_ne_iff.mp (mt (P.support _ _).mp miss))

#print axioms level_card
#print axioms eval_basis
end Shell
end KiwiLean.R420
