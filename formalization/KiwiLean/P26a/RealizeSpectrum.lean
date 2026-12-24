module

public import KiwiLean.P26a.SpectralProjection
public import KiwiLean.P26a.PencilSemisimple
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Polynomial.Splits

public section

/-!
# Realizing the moving spectrum after scalar extension

A split squarefree annihilator on the moving space gives spanning eigenvectors
in the fixed ambient coordinates. It suffices to have anisotropy before
extension of scalars. The splitting field need only split the minimal
polynomial of the restriction to the moving space.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

open Polynomial

variable {F K n T : Type*} [Field F] [Field K] [Algebra F K] [Fintype n] [Fintype T]

section Decomposition

variable {V : Type*} [AddCommGroup V] [Module K V]
  (Y : Module.End K V) (J : Submodule K V) (inv : ∀ a ∈ J, Y a ∈ J)

include inv in
private theorem polynomial_mem (q : K[X]) (a : V) (ha : a ∈ J) : aeval Y q a ∈ J := by
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C, Module.algebraMap_end_apply]; exact J.smul_mem _ ha
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact J.add_mem hp hq
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, Module.End.mul_apply, aeval_X]
    exact inv _ ih

include inv in
/-- Removing the factor X − c from p gives q. For p(Y)a = 0 the vector
q(Y)a / q(c) is the c-component, and the difference is killed by q(Y). -/
theorem mem_of_split_squarefree (U : Submodule K V)
    (eig : ∀ c : K, ∀ b ∈ J, Y b = c • b → b ∈ U)
    (p : K[X]) (sq : Squarefree p) (split : p.Splits) (a : V) (ha : a ∈ J)
    (kill : aeval Y p a = 0) : a ∈ U := by
  by_cases hd : p.degree = 0
  · have hc : p.coeff 0 ≠ 0 := by
      intro h
      exact sq.ne_zero ((eq_C_of_degree_eq_zero hd).trans (by rw [h, map_zero]))
    rw [eq_C_of_degree_eq_zero hd, aeval_C, Module.algebraMap_end_apply] at kill
    rw [(smul_eq_zero.mp kill).resolve_left hc]
    exact U.zero_mem
  obtain ⟨c, hc⟩ := split.exists_eval_eq_zero hd
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hc
  rw [hq] at sq kill
  have sq' := sq.of_mul_right
  have split' : q.Splits := split.of_dvd (hq.symm ▸ sq.ne_zero) (by rw [hq]; exact dvd_mul_left _ _)
  have hcq : q.eval c ≠ 0 := by
    intro hz
    exact (prime_X_sub_C c).not_isUnit (sq _ (mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hz)))
  let b := aeval Y q a
  have hb : b ∈ J := polynomial_mem Y J inv q a ha
  have he : Y b = c • b := by
    rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, sub_eq_zero] at kill
    exact kill
  have hk : aeval Y q (a - (q.eval c)⁻¹ • b) = 0 := by
    rw [map_sub, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul he, inv_smul_smul₀ hcq]
    exact sub_self _
  have sub := mem_of_split_squarefree U eig q sq' split' _
    (J.sub_mem ha (J.smul_mem _ hb)) hk
  simpa only [sub_add_cancel] using U.add_mem sub (U.smul_mem (q.eval c)⁻¹ (eig c b hb he))
termination_by p.natDegree
decreasing_by
  rw [hq, natDegree_mul (prime_X_sub_C c).ne_zero sq'.ne_zero, natDegree_X_sub_C]
  exact Nat.lt_add_of_pos_left Nat.one_pos

end Decomposition

variable (A : Pencil K n T)

/-- All eigenvectors in J, indexed together with their eigenvalues. -/
theorem Pencil.spectrum_of_split_squarefree
    (inv : ∀ a ∈ A.J, (A.M A.y).mulVecLin a ∈ A.J)
    (p : K[X]) (sq : Squarefree p) (split : p.Splits)
    (kill : ∀ a ∈ A.J, aeval (A.M A.y).mulVecLin p a = 0) :
    Spectrum A (fun i : Σ c : K, A.block c => i.2.val) Sigma.fst where
  span := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (A.mem_block.mp i.2.property).1
    · intro a ha
      refine mem_of_split_squarefree _ _ inv _ ?_ p sq split a ha (kill a ha)
      intro c b hb he
      exact Submodule.subset_span ⟨⟨c, b, A.mem_block.mpr ⟨hb, he⟩⟩, rfl⟩
  eigen i := (A.mem_block.mp i.2.property).2

/-- Coordinates of the moving space over the original field L. The map j
takes vectors defined over L into the ambient coordinates over K. -/
structure Ground (L V : Type*) [Field L] [Algebra L K] [AddCommGroup V] [Module L V]
    (A : Pencil K n T) where
  B : LinearMap.BilinForm L V
  Y : Module.End L V
  j : V →ₗ[L] (n → K)
  span : Submodule.span K (Set.range j) = A.J
  pairing : ∀ a b, A.B (j a) (j b) = algebraMap L K (B a b)
  action : ∀ a, (A.M A.y).mulVecLin (j a) = j (Y a)
  an : ∀ a, B a a = 0 → a = 0

variable {A} {L V : Type*} [Field L] [Algebra L K] [AddCommGroup V] [Module L V]
  (G : Ground L V A)

include G in
theorem Ground.invariant (a : n → K) (ha : a ∈ A.J) : (A.M A.y).mulVecLin a ∈ A.J := by
  rw [← G.span] at ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨x, rfl⟩ := h
    rw [G.action, ← G.span]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact A.J.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact A.J.add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact A.J.smul_mem c ha

theorem Ground.polynomial (p : L[X]) (a : V) :
    aeval (A.M A.y).mulVecLin (p.map (algebraMap L K)) (G.j a) = G.j (aeval G.Y p a) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.map_C, aeval_C, aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul, map_smul]
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, hp, hq]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, Polynomial.map_mul, Polynomial.map_X, map_mul, map_mul,
      aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih, G.action]

theorem Ground.kill (a : n → K) (ha : a ∈ A.J) :
    aeval (A.M A.y).mulVecLin ((minpoly L G.Y).map (algebraMap L K)) a = 0 := by
  rw [← G.span] at ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨x, rfl⟩ := h
    rw [G.polynomial, minpoly.aeval, LinearMap.zero_apply, map_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

variable [FiniteDimensional L V]

theorem Ground.semisimple : G.Y.IsSemisimple := by
  apply PencilSemisimple.anisotropic_selfAdjoint_isSemisimple G.B _ G.an
  · intro a b
    apply (algebraMap L K).injective
    rw [← G.pairing, ← G.pairing, ← G.action, ← G.action, A.self]
  · intro a b
    apply (algebraMap L K).injective
    rw [← G.pairing, ← G.pairing, A.symm]

include G in
/-- The basis expansion using the ground dual basis extends by K-linearity.
This proves nondegeneracy on J without using anisotropy over K. -/
theorem Ground.nondeg (a : n → K) (ha : a ∈ A.J) (test : ∀ b ∈ A.J, A.B b a = 0) : a = 0 := by
  have nd : G.B.Nondegenerate :=
    ⟨fun x h => G.an x (h x), fun x h => G.an x (h x)⟩
  let b := Module.finBasis L V
  let d := fun i => (G.B.toDual nd).symm (b.coord i)
  have expand : ∀ x ∈ A.J, ∑ i, A.B (G.j (d i)) x • G.j (b i) = x := by
    intro x hx
    rw [← G.span] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨y, rfl⟩ := h
      simp only [G.pairing, d, LinearMap.BilinForm.apply_toDual_symm_apply,
        Module.Basis.coord_apply, IsScalarTower.algebraMap_smul, ← map_smul, ← map_sum,
        b.sum_repr]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]
  have mem (i) : G.j (d i) ∈ A.J := G.span ▸ Submodule.subset_span (Set.mem_range_self _)
  exact (expand a ha).symm.trans (by simp only [fun i => test _ (mem i), zero_smul, Finset.sum_const_zero])

variable [PerfectField L]

theorem Ground.spectrum (split : ((minpoly L G.Y).map (algebraMap L K)).Splits) :
    Spectrum A (fun i : Σ c : K, A.block c => i.2.val) Sigma.fst :=
  A.spectrum_of_split_squarefree G.invariant _
    (PerfectField.separable_iff_squarefree.mpr G.semisimple.minpoly_squarefree).map.squarefree
    split G.kill

/-- The two-form conclusion over the splitting field. All use of anisotropy
is confined to the original field L. -/
theorem Ground.proportional [CharZero K] (D : Directions F A)
    (split : ((minpoly L G.Y).map (algebraMap L K)).Splits)
    (injective : Function.Injective A.L)
    (first : ∀ f : T → n → K, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → K, ∀ x, f x = (A.X x).mulVecLin u)
    (second : ∀ b : T → T → K, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • A.basis a) :
    ∃ c : K, A.y = c • A.ell :=
  proportional_of_spectrum D (G.spectrum split) injective G.nondeg first second

#print axioms Pencil.spectrum_of_split_squarefree
#print axioms Ground.nondeg
#print axioms Ground.spectrum
#print axioms Ground.proportional

end KiwiLean.P26a.PencilBridge
