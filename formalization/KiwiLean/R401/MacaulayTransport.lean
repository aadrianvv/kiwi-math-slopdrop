module

public import KiwiLean.R401.FreeVariableHilbert

@[expose] public section

/-!
# R401: compare the two standard Macaulay encodings

This file is a small adapter only: it uses no external proof source.
The two numerical recursions agree, and a finite nonempty variable
alphabet can be numbered without changing any homogeneous quotient dimension.
-/

namespace KiwiLean.R401.MacaulayTransport

open Module ColexShadow InverseSystemQuotient FreeVariableHilbert

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Greatest eligible top binomial, with the standard finite search bound. -/
def largestTop (k s : ℕ) : ℕ := Nat.findGreatest (fun a => a.choose (k+1) ≤ s) (s+k+1)

private theorem last_search_exceeds (k s : ℕ) : s < (s+k+1).choose (k+1) := by
  suffices s+1 ≤ (s+k+1).choose (k+1) by omega
  induction k with
  | zero => simp
  | succ k h =>
    rw [show s+(k+1)+1=(s+k+1)+1 by omega, Nat.choose_succ_succ']
    exact h.trans (Nat.le_add_right _ _)

theorem largestTop_eq_greedyTop (k s : ℕ) : largestTop k s = greedyTop k s+k := by
  have standard := greedyTop_interval k s
  have bounded : greedyTop k s+k ≤ s+k+1 := by
    by_contra! tooHigh
    have le := Nat.choose_le_choose (k+1) (by omega : s+k+1≤greedyTop k s+k)
    have hi := last_search_exceeds k s
    omega
  apply le_antisymm
  · by_contra! tooHigh
    have le := Nat.choose_le_choose (k+1) (by omega : greedyTop k s+k+1≤largestTop k s)
    have chosen : (largestTop k s).choose (k+1) ≤ s :=
      Nat.findGreatest_spec (P := fun a => a.choose (k+1) ≤ s) (Nat.zero_le _) (by simp)
    omega
  · exact Nat.le_findGreatest (P := fun a => a.choose (k+1) ≤ s) bounded standard.1

/-- Abstract computation equations, shared by the standard greatest-top
recursion. No arbitrary alternative growth constant is hidden here. -/
structure GreatestTopRecurrence (F : ℕ → ℕ → ℕ) : Prop where
  zero : ∀ a, F 0 a = 0
  succ : ∀ k a, F (k+1) a =
    (largestTop k a+1).choose (k+2) + F k (a-(largestTop k a).choose (k+1))

theorem eq_macaulayRaise {F : ℕ → ℕ → ℕ} (form : GreatestTopRecurrence F) (k s : ℕ) :
    F k s = macaulayRaise k s := by
  induction k generalizing s with
  | zero => exact form.zero s
  | succ k ih =>
    rw [form.succ, largestTop_eq_greedyTop, ih]
    rfl

section Rename

variable {K : Type*} [Field K] {σ τ : Type*}

def renameIdeal (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial τ K) :=
  I.map (MvPolynomial.renameEquiv K e).toRingHom

theorem mem_renameIdeal (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (q : MvPolynomial τ K) :
    q ∈ renameIdeal e I ↔ ∃ p ∈ I, MvPolynomial.rename e p = q :=
  Ideal.mem_map_iff_of_surjective _ (MvPolynomial.renameEquiv K e).surjective

theorem renameIdeal_component (e : σ ≃ τ) {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) :
    ∀ q ∈ renameIdeal e I, ∀ l, MvPolynomial.homogeneousComponent l q ∈ renameIdeal e I := by
  intro q hq l
  obtain ⟨p,hp,rfl⟩ := (mem_renameIdeal e I q).mp hq
  rw [← MvPolynomial.rename_homogeneousComponent]
  apply Ideal.mem_map_of_mem
  exact MvPolynomial.homogeneousComponent_mem_of_mem hom hp l

/-- Rename variables on a single homogeneous grade. -/
def renameGrade (e : σ ≃ τ) (l : ℕ) :
    MvPolynomial.homogeneousSubmodule σ K l ≃ₗ[K] MvPolynomial.homogeneousSubmodule τ K l := by
  let R := MvPolynomial.renameEquiv K e
  let f := R.toLinearMap.domRestrict (MvPolynomial.homogeneousSubmodule σ K l)
  let g := f.codRestrict (MvPolynomial.homogeneousSubmodule τ K l)
    (fun p => p.property.rename_isHomogeneous)
  apply LinearEquiv.ofBijective g
  constructor
  · intro p q h
    exact Subtype.ext (R.injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨p,eq⟩ := R.surjective (q : MvPolynomial τ K)
    have hp : p ∈ MvPolynomial.homogeneousSubmodule σ K l := by
      apply (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff e.injective).mp
      rw [show MvPolynomial.rename e p = q by exact eq]
      exact q.property
    exact ⟨⟨p,hp⟩,Subtype.ext eq⟩

theorem quotientPiece_finrank_rename (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) (l : ℕ) :
    finrank K (quotientPiece (renameIdeal e I) l) = finrank K (quotientPiece I l) := by
  let P := (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule σ K l).subtype
  let Q := ((renameIdeal e I).restrictScalars K).comap (MvPolynomial.homogeneousSubmodule τ K l).subtype
  let f : MvPolynomial.homogeneousSubmodule σ K l ≃ₗ[K] MvPolynomial.homogeneousSubmodule τ K l :=
    renameGrade e l
  have matchMap : P.map f.toLinearMap = Q := by
    ext q
    change (∃ p : MvPolynomial.homogeneousSubmodule σ K l, (p : MvPolynomial σ K) ∈ I ∧ f p = q) ↔
      (q : MvPolynomial τ K) ∈ renameIdeal e I
    rw [mem_renameIdeal]
    constructor
    · rintro ⟨p,hp,eq⟩
      exact ⟨p, hp, congrArg Subtype.val eq⟩
    · rintro ⟨p,hp,eq⟩
      have grade : p ∈ MvPolynomial.homogeneousSubmodule σ K l := by
        apply (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff e.injective).mp
        rw [eq]; exact q.property
      exact ⟨⟨p,grade⟩,hp,Subtype.ext eq⟩
  exact (Submodule.Quotient.equiv P Q f matchMap).finrank_eq.symm

theorem quotientPiece_finrank_empty [IsEmpty σ] (I : Ideal (MvPolynomial σ K)) {l : ℕ} (hl : 0<l) :
    finrank K (quotientPiece I l) = 0 := by
  have zeroGrade : MvPolynomial.homogeneousSubmodule σ K l = ⊥ := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    have empty : Set.range (MvPolynomial.X : σ → MvPolynomial σ K) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨i,_⟩
      exact isEmptyElim i
    rw [empty, Submodule.span_empty]
    change (0 : Submodule K (MvPolynomial σ K))^l=0
    exact zero_pow hl.ne'
  have smallGrade : Subsingleton (MvPolynomial.homogeneousSubmodule σ K l) := by
    rw [zeroGrade]; infer_instance
  have smallQuotient : Subsingleton (quotientPiece I l) := by
    let W := (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule σ K l).subtype
    constructor
    intro a b
    obtain ⟨p,rfl⟩ := Submodule.mkQ_surjective W a
    obtain ⟨q,rfl⟩ := Submodule.mkQ_surjective W b
    exact congrArg W.mkQ (Subsingleton.elim p q)
  exact finrank_zero_of_subsingleton

end Rename

/-- The external supplier type on the numbered nonempty alphabet, with
the same component-wise hypothesis and without a new proposition definition of degree pieces. -/
def NumberedMacaulayBound (K : Type*) [Field K] (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n l : ℕ), 1 ≤ l →
    ∀ I : Ideal (MvPolynomial (Fin (n+1)) K),
    (∀ p ∈ I, ∀ i, MvPolynomial.homogeneousComponent i p ∈ I) →
      finrank K (quotientPiece I (l+1)) ≤ F l (finrank K (quotientPiece I l))

/-- No change to the Hilbert growth target: just transport numbering
and compare the two finite greedy computations. -/
theorem hilbert_growth_of_numbered {K : Type*} [Field K] {F : ℕ → ℕ → ℕ}
    (form : GreatestTopRecurrence F) (bound : NumberedMacaulayBound K F) :
    MacaulayHilbertGrowth K := by
  intro σ fσ I hom l positive
  by_cases hσ : Nonempty σ
  · let n := Fintype.card σ-1
    have card : n+1 = Fintype.card σ := by
      have nonzero := Fintype.card_pos_iff.mpr hσ
      dsimp [n]; omega
    let e := (Fintype.equivFin σ).trans (Fin.castOrderIso card.symm).toEquiv
    have h := bound n l positive (renameIdeal e I) (renameIdeal_component e hom)
    rw [quotientPiece_finrank_rename, quotientPiece_finrank_rename, eq_macaulayRaise form] at h
    exact h
  · have emptyType : IsEmpty σ := not_nonempty_iff.mp hσ
    rw [quotientPiece_finrank_empty I (by omega : 0<l+1), quotientPiece_finrank_empty I positive,
      macaulayRaise_zero]

end

end KiwiLean.R401.MacaulayTransport
