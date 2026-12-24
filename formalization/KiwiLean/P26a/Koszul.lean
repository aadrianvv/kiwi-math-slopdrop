module

public import KiwiLean.P26a.AlgebraicLemma

public section

/-!
# Linear relations on the parameter forms

In §4 the first five parameters form a regular sequence. For their
degree-one syzygies we need only regularity from degree one to degree
two at each step. The two-form lemma proves this same property for the
last form after adjoining ℓ. Thus all seven forms have only Koszul
linear syzygies.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Koszul

open GradedPencil PencilBridge

variable {L U Q : Type*} [Field L] [AddCommGroup U] [Module L U]
    [AddCommGroup Q] [Module L Q] {d : ℕ}

@[expose] def prepend (x : U) (t : Fin d → U) : Fin (d + 1) → U :=
  Fin.cons (α := fun _ => U) x t

omit [AddCommGroup U] in
@[simp] theorem prepend_zero (x : U) (t : Fin d → U) : prepend x t 0 = x :=
  Fin.cons_zero ..

omit [AddCommGroup U] in
@[simp] theorem prepend_succ (x : U) (t : Fin d → U) (i : Fin d) :
    prepend x t i.succ = t i := Fin.cons_succ ..

variable (μ : U →ₗ[L] U →ₗ[L] Q)

/-- Multiplication by x is injective from degree one to degree two
after quotienting by the forms t. -/
@[expose] def RegularAt (t : Fin d → U) (x : U) : Prop :=
  ∀ (u : U) (v : Fin d → U), μ x u + ∑ i, μ (t i) (v i) = 0 →
    u ∈ Submodule.span L (Set.range t)

/-- Degree-one regularity, adjoining the forms from right to left. -/
@[expose] def LinearRegular : (d : ℕ) → (Fin d → U) → Prop
  | 0, _ => True
  | k + 1, t => LinearRegular k (fun i => t i.succ) ∧ RegularAt μ (fun i => t i.succ) (t 0)

/-- Every linear relation is a sum of the elementary skew relations. -/
@[expose] def OnlyKoszul (t : Fin d → U) : Prop :=
  ∀ u : Fin d → U, ∑ i, μ (t i) (u i) = 0 →
    ∃ S : Fin d → Fin d → L, (∀ i j, S i j = -S j i) ∧
      ∀ i, u i = ∑ j, S i j • t j

variable {μ} (sym : ∀ a b, μ a b = μ b a)

include sym in
theorem OnlyKoszul.prepend_form {t : Fin d → U} {x : U}
    (old : OnlyKoszul μ t) (step : RegularAt μ t x) : OnlyKoszul μ (prepend x t) := by
  intro u hu
  rw [Fin.sum_univ_succ, prepend_zero] at hu
  simp only [prepend_succ] at hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
    (step (u 0) (fun i => u i.succ) hu)
  have tail : ∑ i : Fin d, μ (t i) (u i.succ + c i • x) = 0 := by
    simp only [map_add, map_smul, Finset.sum_add_distrib, sym (t _) x]
    rw [← hc, map_sum] at hu
    simp only [map_smul] at hu
    rw [add_comm]
    exact hu
  obtain ⟨S, skew, hS⟩ := old _ tail
  let M := prepend (prepend 0 c) (fun i => prepend (-c i) (S i))
  refine ⟨M, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [M]
    exact skew _ _
  · intro i
    rw [Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => simpa only [M, prepend_zero, prepend_succ, zero_smul, zero_add] using hc.symm
    | succ i =>
      simp only [M, prepend_zero, prepend_succ, neg_smul]
      rw [← hS i, add_comm, add_neg_cancel_right]

include sym in
theorem LinearRegular.onlyKoszul {t : Fin d → U} (h : LinearRegular μ d t) : OnlyKoszul μ t := by
  induction d with
  | zero =>
    intro _ _
    exact ⟨fun _ _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [LinearRegular] at h
    have e : prepend (t 0) (fun i => t i.succ) = t := Fin.cons_self_tail t
    rw [← e]
    exact OnlyKoszul.prepend_form sym (ih h.1) h.2

variable {F R n T : Type*} [CommRing R] [Algebra L R] {P : Pieces L R}

/-- The degree-one quotient and the induced map in degree two. -/
structure Reduction (P : Pieces L R) (μ : U →ₗ[L] U →ₗ[L] Q) (t : Fin d → U) where
  q : U →ₗ[L] P.T
  ρ : Q →ₗ[L] R
  ker : LinearMap.ker q = Submodule.span L (Set.range t)
  product : ∀ a b, ρ (μ a b) = (q a : R) * q b

variable {t : Fin d → U} (C : Reduction P μ t)

theorem Reduction.kill (v : Fin d → U) : C.ρ (∑ i, μ (t i) (v i)) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hz : C.q (t i) = 0 := LinearMap.mem_ker.mp
    (C.ker.symm ▸ Submodule.subset_span (Set.mem_range_self i))
  rw [C.product, hz, Submodule.coe_zero, zero_mul]

theorem Reduction.ell {x : U} (hx : C.q x = P.ell)
    (inj : Function.Injective (mul₁ P P.ell)) : RegularAt μ t x := by
  intro u v h
  have eq := congrArg C.ρ h
  rw [map_add, C.kill, C.product, hx, add_zero, map_zero] at eq
  rw [← C.ker, LinearMap.mem_ker]
  apply inj
  apply Subtype.ext
  rw [mul₁_coe, eq, map_zero, Submodule.coe_zero]

theorem Reduction.last {x z : U} (hx : C.q x = P.ell)
    (two : ∀ a : P.T, (∃ w : P.T, (a : R) * C.q z = (P.ell : R) * w) →
      ∃ c : L, a = c • P.ell) : RegularAt μ (prepend x t) z := by
  intro u v h
  rw [Fin.sum_univ_succ, prepend_zero] at h
  simp only [prepend_succ] at h
  have eq := congrArg C.ρ h
  rw [map_add, map_add, C.kill, C.product, C.product, hx, add_zero, map_zero,
    add_eq_zero_iff_eq_neg] at eq
  obtain ⟨c, hc⟩ := two (C.q u) ⟨-C.q (v 0), by rw [Submodule.coe_neg, mul_neg, mul_comm, eq]⟩
  have mem : u - c • x ∈ Submodule.span L (Set.range t) := by
    rw [← C.ker, LinearMap.mem_ker, map_sub, map_smul, hx, hc, sub_self]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp mem
  apply (Submodule.mem_span_range_iff_exists_fun L).mpr
  refine ⟨prepend c a, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [prepend_zero, prepend_succ, ha, add_sub_cancel]

variable [FiniteDimensional L P.R] [FiniteDimensional L P.S] {B : Based n T P}
    (H : B.Socle) [FiniteDimensional L R] [Fintype n] [Fintype T]
    [DecidableEq n] [DecidableEq T] [Nonempty n] [CharZero L]

include H in
theorem ell_injective : Function.Injective (mul₁ P P.ell) := by
  have h : ∃ w : P.T, (P.ell : R) * P.ell = (P.ell : R) * w := ⟨P.ell, rfl⟩
  have inj : Function.Injective B.lin :=
    (B.pencil P.ell P.ell h).injective (H.presentation P.ell P.ell h).second
  intro x y he
  apply B.t.equivFun.injective
  apply inj
  rw [B.lin_apply, B.lin_apply, he]

variable [Field F] [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]

include sym H in
/-- In particular, five regular parameters followed by the two generic
forms have only Koszul linear syzygies. -/
theorem Reduction.onlyKoszul (reg : LinearRegular μ d t)
    (x z : U) (hx : C.q x = P.ell) (g : B.Generic F (C.q z)) :
    OnlyKoszul μ (prepend z (prepend x t)) := by
  have first := (reg.onlyKoszul sym).prepend_form sym (C.ell hx (ell_injective H))
  exact first.prepend_form sym (C.last hx (Based.proportional H g))

#print axioms LinearRegular.onlyKoszul
#print axioms Reduction.onlyKoszul

end KiwiLean.P26a.Koszul
