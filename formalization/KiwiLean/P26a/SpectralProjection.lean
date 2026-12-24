module

public import KiwiLean.P26a.PencilBridge
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection

public section

/-!
# The spectral projection on the moving space in P26a

For an eigenvalue c, take the eigenspace inside J and project onto it along
its orthogonal complement in the ambient space. Nondegeneracy on J and the
spanning eigenvectors suffice even if c occurs again outside J.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

open PencilAdvance

variable {F K n T ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype n] [Fintype T]
variable (A : Pencil K n T)

/-- The c-eigenspace of multiplication by y inside J. -/
def Pencil.block (c : K) : Submodule K (n → K) :=
  A.J ⊓ LinearMap.ker ((A.M A.y).mulVecLin - c • LinearMap.id)

theorem Pencil.mem_block {c : K} {a : n → K} :
    a ∈ A.block c ↔ a ∈ A.J ∧ (A.M A.y).mulVecLin a = c • a := by
  rw [Pencil.block, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem Pencil.sub_mem_orthogonal (c : K) (x : n → K) :
    (A.M A.y).mulVecLin x - c • x ∈ A.B.orthogonal (A.block c) := by
  intro a ha
  rw [map_sub, ← A.self, (A.mem_block.mp ha).2, map_smul, LinearMap.smul_apply,
    map_smul, sub_self]

variable {A} {v : ι → n → K} {e : ι → K} (S : Spectrum A v e)

include S in
theorem Spectrum.mem_block (i : ι) {c : K} (hi : e i = c) : v i ∈ A.block c := by
  apply A.mem_block.mpr
  exact ⟨S.span ▸ Submodule.subset_span (Set.mem_range_self i), by rw [S.eigen, hi]⟩

include S in
theorem Spectrum.mem_orthogonal (i : ι) {c : K} (hi : e i ≠ c) :
    v i ∈ A.B.orthogonal (A.block c) := by
  intro a ha
  have h := A.self A.y a (v i)
  rw [(A.mem_block.mp ha).2, S.eigen, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm hi)

variable (nondeg : ∀ a ∈ A.J, (∀ b ∈ A.J, A.B b a = 0) → a = 0)

include S nondeg in
theorem Spectrum.isCompl_block (c : K) :
    IsCompl (A.block c) (A.B.orthogonal (A.block c)) := by
  have refl : A.B.IsRefl := fun a b h => (A.symm b a).trans h
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr
  rw [Submodule.disjoint_def]
  intro a ha ho
  have h : A.J ≤ LinearMap.ker (A.B a) := by
    rw [← S.span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_cases hi : e i = c
    · exact (A.symm _ _).trans (ho _ (S.mem_block i hi))
    · exact S.mem_orthogonal i hi a ha
  exact nondeg a (A.mem_block.mp ha).1 fun b hb =>
    (A.symm b a).trans (LinearMap.mem_ker.mp (h hb))

include S nondeg in
/-- The selected spectral block has an ambient self-adjoint idempotent
commuting with multiplication by y. -/
theorem Spectrum.blocks (k : ι) :
    ∃ (P : Matrix n n K) (p : ι → K), Blocks A.B P (A.M A.y) v p e ∧
      p k = 1 ∧ ∀ i, p i = 1 → e i = e k := by
  classical
  have split := S.isCompl_block nondeg (e k)
  let Q := (A.block (e k)).projection _ split
  have mem (a : n → K) : Q a ∈ A.block (e k) := Submodule.projection_apply_mem split a
  have pair (a b : n → K) : A.B (Q a) b = A.B (Q a) (Q b) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Submodule.sub_projection_mem split b _ (mem a)
  have matrix : (LinearMap.toMatrix' Q).mulVecLin = Q := Matrix.toLin'_toMatrix' Q
  refine ⟨LinearMap.toMatrix' Q, fun i => if e i = e k then 1 else 0, ?_, by simp, ?_⟩
  · refine ⟨?_, ?_, ?_, A.self A.y, ?_, S.eigen, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun a => Submodule.projection_apply_of_mem_left split (mem a)
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
      apply LinearMap.ext
      intro a
      have h : Q ((A.M A.y).mulVecLin a - e k • a) = 0 :=
        Submodule.projection_apply_of_mem_right split (A.sub_mem_orthogonal _ _)
      rw [map_sub, map_smul, sub_eq_zero] at h
      exact ((A.mem_block.mp (mem a)).2).trans h.symm
    · intro a b
      rw [matrix, pair, A.symm, ← pair b a, A.symm]
    · intro i
      rw [matrix]
      by_cases hi : e i = e k
      · rw [ite_eq_left hi, one_smul]
        exact Submodule.projection_apply_of_mem_left split (S.mem_block i hi)
      · rw [ite_eq_right hi, zero_smul]
        exact Submodule.projection_apply_of_mem_right split (S.mem_orthogonal i hi)
    · intro i
      split <;> simp
    · intro i j h
      rw [h]
  · intro i
    by_cases hi : e i = e k <;> simp [hi]

variable [CharZero K]

section Conclusion

variable (D : Directions F A) (spec : Spectrum A v e)
    (injective : Function.Injective A.L)
    (nd : ∀ a ∈ A.J, (∀ b ∈ A.J, A.B b a = 0) → a = 0)
    (first : ∀ f : T → n → K, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → K, ∀ x, f x = (A.X x).mulVecLin u)
    (second : ∀ b : T → T → K, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • A.basis a)

include D spec injective nd first second

/-- Each nonzero eigenvector on J determines the proportionality factor. -/
theorem two_form_of_spectrum (k : ι) (active : v k ≠ 0) :
    A.y = e k • A.ell := by
  obtain ⟨_, _, blocks, selected, single⟩ := spec.blocks nd k
  exact two_form D spec injective nd first second blocks k active selected single

/-- The two-form conclusion requires neither a prescribed projection nor
a choice of an active eigenvector. The case J = 0 follows by injectivity. -/
theorem proportional_of_spectrum : ∃ c : K, A.y = c • A.ell := by
  by_cases h : ∃ k, v k ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact ⟨e k, two_form_of_spectrum D spec injective nd first second k hk⟩
  have trivialJ : A.J ≤ ⊥ := by
    rw [← spec.span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Classical.byContradiction fun hi => h ⟨i, hi⟩
  refine ⟨0, injective ?_⟩
  rw [zero_smul, map_zero]
  exact trivialJ (show A.L A.y ∈ A.J from Submodule.mem_sup_left ⟨A.y, rfl⟩)

end Conclusion

#print axioms Spectrum.blocks
#print axioms two_form_of_spectrum
#print axioms proportional_of_spectrum

end KiwiLean.P26a.PencilBridge
