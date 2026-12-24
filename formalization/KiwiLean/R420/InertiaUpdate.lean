module

public import KiwiLean.R420.InertiaPull
import Mathlib.Tactic.Linarith

public section

/-! # Inertia under a rank-one change of pairing

Agreement on a hyperplane bounds the change of each index by one.
If the rank increases by one, the sign of the correction determines
which index increases.
-/
noncomputable section
namespace KiwiLean.R420.Signature
open Module
set_option autoImplicit false

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {f : Dual ℝ E} {p n : ℕ} {c : ℝ}

private theorem restrict (P : Submodule ℝ E) (f : Dual ℝ E) :
    ∃ T : Submodule ℝ E, T ≤ P ∧ (∀ x ∈ T, f x = 0) ∧ finrank ℝ P ≤ finrank ℝ T + 1 := by
  let g := f.comp P.subtype
  let j := P.subtype.comp g.ker.subtype
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (Subtype.ext e)
  refine ⟨j.range,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact x.val.property
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mp x.property
  rw [LinearMap.finrank_range_of_inj inj]
  have h := g.finrank_range_add_finrank_ker
  have le := g.range.finrank_le
  rw [finrank_self] at le
  omega

theorem hyperplane (eq : ∀ x, f x = 0 → C x x = B x x) :
    pos C ≤ pos B + 1 ∧ neg C ≤ neg B + 1 := by
  obtain ⟨⟨P,hP,h⟩,⟨N,hN,k⟩⟩ := (own C).spaces
  constructor
  · obtain ⟨T,sub,zero,size⟩ := restrict P f
    have same : Positive B T := fun x hx ne => (eq _ (zero _ hx)) ▸ h x (sub hx) ne
    rw [← hP]
    exact size.trans (Nat.add_le_add_right (positive_bound same) _)
  obtain ⟨T,sub,zero,size⟩ := restrict N f
  have same : Positive (-B) T := by
    intro x hx ne
    change 0 < -B x x
    rw [← eq x (zero x hx)]
    exact k x (sub hx) ne
  rw [← hN]
  exact size.trans (Nat.add_le_add_right (negative_bound same) _)

theorem monotone (le : ∀ x, B x x ≤ C x x) : pos B ≤ pos C ∧ neg C ≤ neg B := by
  obtain ⟨P,hP,h⟩ := (own B).spaces.1
  obtain ⟨N,hN,k⟩ := (own C).spaces.2
  have a : Positive C P := fun x hx ne => (h x hx ne).trans_le (le x)
  have b : Positive (-B) N := fun x hx ne => (k x hx ne).trans_le (neg_le_neg (le x))
  exact ⟨hP.ge.trans (positive_bound a),hN.ge.trans (negative_bound b)⟩

theorem one_change (sym : ∀ x y, B x y = B y x) (sym' : ∀ x y, C x y = C y x)
    (eq : ∀ x, f x = 0 → C x x = B x x) (le : ∀ x, B x x ≤ C x x)
    (rank : finrank ℝ C.range = finrank ℝ B.range + 1) :
    pos C = pos B + 1 ∧ neg C = neg B := by
  rw [← sum sym',← sum sym] at rank
  have h := (monotone le).2
  have k := (hyperplane eq).1
  omega

theorem Inertia.add_positive (h : Inertia B p n)
    (sym : ∀ x y, B x y = B y x) (sym' : ∀ x y, C x y = C y x)
    (update : ∀ x, C x x = B x x + c * (f x)^2) (sign : 0 ≤ c)
    (rank : finrank ℝ C.range = finrank ℝ B.range + 1) :
    Inertia C (p+1) n := by
  obtain ⟨hp,hn⟩ := one_change (f:=f) sym sym'
    (fun x z => by rw [update,z]; simp)
    (fun x => by rw [update]; exact le_add_of_nonneg_right (mul_nonneg sign (sq_nonneg _))) rank
  exact ⟨hp.trans (congrArg (· + 1) h.1),hn.trans h.2⟩

theorem Inertia.add_negative (h : Inertia B p n)
    (sym : ∀ x y, B x y = B y x) (sym' : ∀ x y, C x y = C y x)
    (update : ∀ x, C x x = B x x + c * (f x)^2) (sign : c ≤ 0)
    (rank : finrank ℝ C.range = finrank ℝ B.range + 1) :
    Inertia C p (n+1) := by
  rw [← sum sym',← sum sym] at rank
  have eq (x) (z : f x = 0) : C x x = B x x := by rw [update,z]; simp
  have le (x) : C x x ≤ B x x := by
    rw [update]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg sign (sq_nonneg _))
  have a := (monotone le).1
  have b := (hyperplane eq).2
  have pos' : pos C = pos B := by omega
  have neg' : neg C = neg B + 1 := by omega
  exact ⟨pos'.trans h.1,neg'.trans (congrArg (· + 1) h.2)⟩

#print axioms Inertia.add_positive
#print axioms Inertia.add_negative
end KiwiLean.R420.Signature
