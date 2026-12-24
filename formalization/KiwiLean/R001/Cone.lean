import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! The cone step of the prescribed fluctuation argument. Once both
invariant signs are available, removing one term from a unit orbit
produces the negative of that generator, not just its span. -/

namespace KiwiLean.R001

open Finset
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Closure of generators under finite sums and nonnegative rational scaling. -/
inductive NonnegGenerated (G : Set V) : V → Prop
  | zero : NonnegGenerated G 0
  | basic {v : V} : v ∈ G → NonnegGenerated G v
  | add {v w : V} : NonnegGenerated G v → NonnegGenerated G w → NonnegGenerated G (v + w)
  | smul {v : V} {q : ℚ} : 0 ≤ q → NonnegGenerated G v → NonnegGenerated G (q • v)

namespace NonnegGenerated

theorem sum {G : Set V} {I : Type*} (s : Finset I) (f : I → V)
    (h : ∀ i ∈ s, NonnegGenerated G (f i)) : NonnegGenerated G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (G := G)
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The negative of a unit orbit sum plus all its other terms is the
negative of its chosen term. This uses only admissible additions. -/
theorem neg_of_neg_sum {G : Set V} {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → V) {i : I} (hi : i ∈ s)
    (hf : ∀ k ∈ s, NonnegGenerated G (f k))
    (hneg : NonnegGenerated G (-(∑ k ∈ s, f k))) :
    NonnegGenerated G (-f i) := by
  have H := hneg.add (sum (s.erase i) f (fun k hk => hf k (mem_of_mem_erase hk)))
  convert H using 1
  rw [← sum_erase_add _ _ hi]
  abel

theorem mem_span {G : Set V} {v : V} (hv : NonnegGenerated G v) :
    v ∈ Submodule.span ℚ G := by
  induction hv with
  | zero => exact Submodule.zero_mem _
  | basic h => exact Submodule.subset_span h
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul _ _ h => exact Submodule.smul_mem _ _ h

/-- If every generator can be negated inside the cone, unrestricted span
membership is already attainable by nonnegative rational combinations. -/
theorem of_span_of_neg {G : Set V} {v : V} (hv : v ∈ Submodule.span ℚ G)
    (hneg : ∀ w ∈ G, NonnegGenerated G (-w)) : NonnegGenerated G v := by
  suffices h : NonnegGenerated G v ∧ NonnegGenerated G (-v) from h.1
  refine Submodule.span_induction (p := fun v _ => NonnegGenerated G v ∧
    NonnegGenerated G (-v)) (fun w h => ⟨basic h,hneg w h⟩) ?_ ?_ ?_ hv
  · exact ⟨zero,by simpa using zero (G := G)⟩
  · intro x y _ _ hx hy
    exact ⟨hx.1.add hy.1,by simpa only [neg_add] using hx.2.add hy.2⟩
  · intro q x _ hx
    by_cases hq : 0 ≤ q
    · exact ⟨hx.1.smul hq,by simpa only [smul_neg] using hx.2.smul hq⟩
    · have hp : 0 ≤ -q := neg_nonneg.mpr (le_of_not_ge hq)
      have h₁ := hx.2.smul hp
      have h₂ := hx.1.smul hp
      rw [smul_neg, neg_smul, neg_neg] at h₁
      rw [neg_smul] at h₂
      exact ⟨h₁,h₂⟩

/-- The orbit-sum criterion packaged in the form used for the unit
translation action. Linear spanning plus negative orbit sums gives the
entire rational space by nonnegative generators. -/
theorem of_span_of_negative_orbits {G : Set V} {I : Type*} [DecidableEq I]
    {v : V} (hv : v ∈ Submodule.span ℚ G)
    (horbit : ∀ w ∈ G, ∃ (s : Finset I) (f : I → V) (i : I),
      i ∈ s ∧ f i = w ∧ (∀ k ∈ s, f k ∈ G) ∧
        NonnegGenerated G (-(∑ k ∈ s, f k))) :
    NonnegGenerated G v := by
  apply of_span_of_neg hv
  intro w hw
  obtain ⟨s,f,i,hi,he,hG,hN⟩ := horbit w hw
  rw [← he]
  exact neg_of_neg_sum s f hi (fun k hk => basic (hG k hk)) hN

/-- An orbit-cone certificate is a finite list with actual nonnegative
rational coefficients, ready for a common denominator to be cleared. -/
theorem exists_list_certificate {G : Set V} {v : V} (hv : NonnegGenerated G v) :
    ∃ l : List (ℚ × V), (∀ t ∈ l, 0 ≤ t.1 ∧ t.2 ∈ G) ∧
      (l.map (fun t => t.1 • t.2)).sum = v := by
  induction hv with
  | zero => exact ⟨[],by simp,by simp⟩
  | @basic a ha =>
    exact ⟨[(1,a)],by simpa using ha,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨l,hl,el⟩ := h₁
    obtain ⟨m,hm,em⟩ := h₂
    exact ⟨l ++ m,by
      intro t ht
      exact (List.mem_append.mp ht).elim (hl t) (hm t),by simp [el,em]⟩
  | @smul x q hq _ h =>
    obtain ⟨l,hl,el⟩ := h
    let scale : ℚ × V → ℚ × V := fun t => (q * t.1,t.2)
    refine ⟨l.map scale, ?_, ?_⟩
    · intro t ht
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
      exact ⟨mul_nonneg hq (hl w hw).1,(hl w hw).2⟩
    · rw [List.map_map, ← el]
      clear el hl
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, scale, mul_smul]
        rw [smul_add]
        exact congrArg (q • t.1 • t.2 + ·) ih

/-- Clearing one common positive denominator turns any orbit-cone
certificate into genuine nonnegative integer multiplicities. -/
theorem exists_integral_certificate {G : Set V} {v : V} (hv : NonnegGenerated G v) :
    ∃ (D : ℕ) (l : List (ℕ × V)), 0 < D ∧ (∀ t ∈ l, t.2 ∈ G) ∧
      (l.map (fun t => (t.1 : ℚ) • t.2)).sum = (D : ℚ) • v := by
  obtain ⟨l,hl,el⟩ := exists_list_certificate hv
  let D := (l.map fun t => t.1.den).prod
  have hD : 0 < D := by
    exact List.prod_pos (fun p hp => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
      exact t.1.den_pos)
  let clear : ℚ × V → ℕ × V := fun t => (D/t.1.den*t.1.num.toNat,t.2)
  refine ⟨D,l.map clear,hD,?_,?_⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact (hl w hw).2
  · rw [← el, List.smul_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have Hdvd : t.1.den ∣ D := List.dvd_prod (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have H := Nat.div_mul_cancel Hdvd
    change D / t.1.den * t.1.den = D at H
    have Hq : (↑(D / t.1.den) : ℚ) * (t.1.den : ℚ) = D := by exact_mod_cast H
    have hnum : (t.1.num.toNat : ℚ) = t.1.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hl t ht).1)
    have hden : (t.1.den : ℚ) ≠ 0 := by exact_mod_cast t.1.den_ne_zero
    have hq : (t.1.num : ℚ) = t.1.den * t.1 :=
      ((div_eq_iff hden).mp (Rat.num_div_den _)).trans (mul_comm ..)
    simp only [Function.comp_apply, clear, Nat.cast_mul, hnum, hq, ← mul_smul,
      ← mul_assoc, Hq]

end NonnegGenerated

#print axioms NonnegGenerated.neg_of_neg_sum
#print axioms NonnegGenerated.of_span_of_neg
#print axioms NonnegGenerated.of_span_of_negative_orbits
#print axioms NonnegGenerated.exists_list_certificate
#print axioms NonnegGenerated.exists_integral_certificate

end KiwiLean.R001
