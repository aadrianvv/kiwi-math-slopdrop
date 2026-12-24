module

public import KiwiLean.P26a.ApexVariable

public section

/-!
# Eliminating an apex variable

A linear form nonzero at the apex expresses the apex variable in terms
of its neighbors. All other variables outside the star are killed. The
substitution fixes every polynomial in the link variables.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

noncomputable section

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Field F] (Δ : Complex V) (v : V)
    [Fintype (Δ.Neighbors v)] (x : V → F)

@[expose] def liftLink : MvPolynomial (Δ.Neighbors v) F →ₐ[F] MvPolynomial V F :=
  rename Subtype.val

@[expose] def row (y : V → F) (z : Δ.Neighbors v) : F :=
  y z.val + y v * (-(x z.val / x v))

@[expose] def substitute : MvPolynomial V F →ₐ[F] MvPolynomial (Δ.Neighbors v) F := by
  classical
  exact aeval fun i => (if i = v then form (fun z : Δ.Neighbors v => -(x z.val / x v)) else 0)
    + (if h : Δ.Edge v i then X ⟨i,h⟩ else 0)

theorem substitute_neighbor (z : Δ.Neighbors v) :
    substitute Δ v x (X z.val) = X z := by
  classical
  simp [substitute,z.property,z.property.1.symm]

theorem substitute_other {i : V} (ne : i ≠ v) (bad : ¬ Δ.Edge v i) :
    substitute Δ v x (X i) = 0 := by
  classical
  simp [substitute,ne,bad]

theorem substitute_lift (q : MvPolynomial (Δ.Neighbors v) F) :
    substitute Δ v x (liftLink Δ v q) = q := by
  have eq : (substitute Δ v x).comp (liftLink Δ v) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro z
    rw [AlgHom.comp_apply,liftLink,rename_X,substitute_neighbor]
    rfl
  exact DFunLike.congr_fun eq q

variable [Fintype V]

theorem substitute_form (y : V → F) : substitute Δ v x (form y) = form (row Δ v x y) := by
  classical
  let f (i : V) : MvPolynomial (Δ.Neighbors v) F :=
    if h : Δ.Edge v i then X ⟨i,h⟩ else 0
  have sum : ∑ i, y i • f i = ∑ z : Δ.Neighbors v, y z.val • X z := by
    let s := Finset.univ.filter (Δ.Edge v)
    have small : ∑ i, y i • f i = ∑ i ∈ s, y i • f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have ne : ¬ Δ.Edge v i := fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      simp [f,ne]
    rw [small, Finset.sum_subtype s (p := Δ.Edge v) (by intro i; simp [s])]
    apply Finset.sum_congr rfl
    intro z _
    simp [f,z.property]
  let g := form (fun z : Δ.Neighbors v => -(x z.val / x v))
  have apply (i : V) : substitute Δ v x (X i) = (if i = v then g else 0) + f i := by
    rw [substitute, aeval_X]
  rw [form, map_sum]
  simp only [map_smul, apply, smul_add, Finset.sum_add_distrib, sum, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [form,row,g,add_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]
  exact add_comm _ _

theorem substitute_zero (ne : x v ≠ 0) : substitute Δ v x (form x) = 0 := by
  rw [substitute_form, form]
  apply Finset.sum_eq_zero
  intro i _
  rw [row,mul_neg,mul_div_cancel₀ _ ne,add_neg_cancel,zero_smul]

#print axioms substitute_form
#print axioms substitute_zero

end
end KiwiLean.P26a.FaceRing.Stars
