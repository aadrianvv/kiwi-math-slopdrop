module

public import KiwiLean.R420.InertiaOpen
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

public section

/-! # Inertia is constant in any continuous family of fixed rank

The ambient space is merely a finite-dimensional vector space. The
radical may vary, which allows raw monomial representatives to be
used throughout a deformation.
-/
noncomputable section
namespace KiwiLean.R420.Signature
open Module Topology Filter
set_option autoImplicit false

variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace X]

@[expose] def Inertia (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p n : ℕ) :=
  sigPos (LinearMap.BilinMap.toQuadraticMap B) = p ∧
  sigNeg (LinearMap.BilinMap.toQuadraticMap B) = n

variable [FiniteDimensional ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {p n : ℕ}
local notation "Q" => LinearMap.BilinMap.toQuadraticMap

theorem positive_bound {P : Submodule ℝ E} (h : Positive B P) : finrank ℝ P ≤ sigPos (Q B) :=
  le_sigPos_of_posDef _ (fun x hx => h _ x.property (fun e => hx (Subtype.ext e)))

theorem negative_bound {P : Submodule ℝ E} (h : Positive (-B) P) : finrank ℝ P ≤ sigNeg (Q B) :=
  le_sigNeg_of_negDef _ (fun x hx => h _ x.property (fun e => hx (Subtype.ext e)))

theorem Inertia.spaces (h : Inertia B p n) :
    (∃ P : Submodule ℝ E, finrank ℝ P = p ∧ Positive B P) ∧
    (∃ N : Submodule ℝ E, finrank ℝ N = n ∧ Positive (-B) N) := by
  obtain ⟨P,hP,pos⟩ := exists_finrank_eq_sigPos_and_posDef (Q B)
  obtain ⟨N,hN,neg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q B)
  refine ⟨⟨P,hP.trans h.1,fun x hx ne => ?_⟩,⟨N,hN.trans h.2,fun x hx ne => ?_⟩⟩
  · exact pos ⟨x,hx⟩ (fun e => ne (congrArg Subtype.val e))
  exact neg ⟨x,hx⟩ (fun e => ne (congrArg Subtype.val e))

theorem sum_rank (sym : ∀ x y, B x y = B y x) :
    sigPos (Q B) + sigNeg (Q B) = finrank ℝ B.range := by
  let _ : Invertible (2:ℝ) := invertibleOfNonzero two_ne_zero
  have eq : (Q B).radical = B.ker := by
    rw [QuadraticMap.radical_eq_ker_associated]
    exact congrArg LinearMap.ker (QuadraticMap.associated_left_inverse ℝ sym)
  have size := QuadraticForm.sigPos_add_sigNeg_add_radical («Q»:=Q B)
  rw [eq] at size
  exact Nat.add_right_cancel (size.trans B.finrank_range_add_finrank_ker.symm)

theorem Inertia.rank (h : Inertia B p n) (sym : ∀ x y, B x y = B y x) :
    finrank ℝ B.range = p+n := by rw [← sum_rank sym,h.1,h.2]

theorem of_bounds (sym : ∀ x y, B x y = B y x) (rank : finrank ℝ B.range ≤ p+n)
    (pos : p ≤ sigPos (Q B)) (neg : n ≤ sigNeg (Q B)) : Inertia B p n := by
  rw [← sum_rank sym] at rank
  exact ⟨by omega,by omega⟩

theorem of_spaces (sym : ∀ x y, B x y = B y x) (rank : finrank ℝ B.range ≤ p+n)
    {P N : Submodule ℝ E} (pos : Positive B P) (neg : Positive (-B) N)
    (pdim : p ≤ finrank ℝ P) (ndim : n ≤ finrank ℝ N) : Inertia B p n :=
  of_bounds sym rank (pdim.trans (positive_bound pos)) (ndim.trans (negative_bound neg))

variable {A : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {a b : X} {r : ℕ}

theorem lower_open (c : ∀ x y, Continuous (fun t => A t x y)) :
    ∀ᶠ t in 𝓝 a, sigPos (Q (A a)) ≤ sigPos (Q (A t)) ∧ sigNeg (Q (A a)) ≤ sigNeg (Q (A t)) := by
  have base : Inertia (A a) (sigPos (Q (A a))) (sigNeg (Q (A a))) := ⟨rfl,rfl⟩
  obtain ⟨⟨P,hP,p₀⟩,⟨N,hN,n₀⟩⟩ := base.spaces
  have c' (x y : E) : Continuous (fun t => (-A t) x y) := (c x y).neg
  filter_upwards [open_positive c p₀,open_positive (B:=fun t => -A t) c' n₀] with t hp hn
  exact ⟨hP.ge.trans (positive_bound hp),hN.ge.trans (negative_bound hn)⟩

private theorem fixed (c : ∀ x y, Continuous (fun t => A t x y))
    (sym : ∀ t x y, A t x y = A t y x) (rank : ∀ t, finrank ℝ (A t).range = r) :
    Continuous (fun t => sigPos (Q (A t))) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply ContinuousAt.congr (f:=fun _ => sigPos (Q (A u))) continuousAt_const
  filter_upwards [lower_open (a:=u) c] with t h
  have e := (sum_rank (sym t)).trans (rank t)
  have e' := (sum_rank (sym u)).trans (rank u)
  change sigPos (Q (A u)) = sigPos (Q (A t))
  omega

theorem Inertia.transfer {s : Set X} (h : Inertia (A a) p n) (conn : IsPreconnected s)
    (c : ∀ x y, ContinuousOn (fun t => A t x y) s)
    (sym : ∀ t ∈ s, ∀ x y, A t x y = A t y x)
    (rank : ∀ t ∈ s, finrank ℝ (A t).range = r)
    (ha : a ∈ s) (hb : b ∈ s) : Inertia (A b) p n := by
  have cont : ContinuousOn (fun t => sigPos (Q (A t))) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed (A:=fun u : s => A u.val) (r:=r)
      (fun x y => continuousOn_iff_continuous_domRestrict.mp (c x y))
      (fun u => sym _ u.property) (fun u => rank _ u.property)
  have pos : sigPos (Q (A b)) = p := (conn.constant cont hb ha).trans h.1
  have size := (rank b hb).trans ((rank _ ha).symm.trans (h.rank (sym _ ha)))
  rw [← sum_rank (sym _ hb),pos] at size
  exact ⟨pos,Nat.add_left_cancel size⟩

#print axioms Inertia.transfer
end KiwiLean.R420.Signature
