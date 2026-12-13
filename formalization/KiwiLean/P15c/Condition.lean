module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
Conditioning away the dependencies in §2. We prescribe the unmarked forms
after quotienting the dual by the span of the selected marked forms.
The resulting vector translates between fibers without changing marked digits.
-/

@[expose] public section
namespace KiwiLean.P15c
open Finset Module Submodule
noncomputable section

variable {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
  {u : ι → Dual F V} {w : κ → Dual F V}

/-- A translation realizing arbitrary unmarked increments and killing all
selected marked forms. The marked forms may themselves have dependencies. -/
theorem exists_translate [FiniteDimensional F V] (hu : LinearIndependent F u)
    (hd : Disjoint (span F (Set.range u)) (span F (Set.range w))) (a : ι → F) :
    ∃ t : V, (∀ i, u i t = a i) ∧ (∀ j, w j t = 0) := by
  let W := span F (Set.range w)
  have hi := hu.map (f := W.mkQ) (by rwa [ker_mkQ])
  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective
    (f := Finsupp.linearCombination F (W.mkQ ∘ u)) hi (Finsupp.linearCombination F a)
  obtain ⟨t, ht⟩ := (evalEquiv F V).surjective (f.comp W.mkQ)
  have he (v : Dual F V) : v t = f (W.mkQ v) := DFunLike.congr_fun ht v
  refine ⟨t, fun i => ?_, fun j => ?_⟩
  · rw [he]
    have h := DFunLike.congr_fun hf (Finsupp.single i 1)
    simpa [LinearMap.dualMap_apply] using h
  · have hw : w j ∈ W := subset_span (Set.mem_range_self j)
    rw [he, mkQ_apply, (Quotient.mk_eq_zero W).mpr hw, map_zero]

variable [Fintype V]

/-- Inputs with exactly the specified unmarked digits, before relabeling. -/
def fiber (u : ι → Dual F V) (a : ι → F) : Finset V := by
  classical
  exact univ.filter fun x => ∀ i, u i x = a i

@[simp] theorem mem_fiber {x : V} {a : ι → F} :
    x ∈ fiber u a ↔ ∀ i, u i x = a i := by
  classical
  simp [fiber]

theorem fiber_pos (hu : LinearIndependent F u) (a : ι → F) :
    0 < (fiber u a).card := by
  let _ : FiniteDimensional F V := Module.Finite.of_finite
  obtain ⟨t, h, _⟩ := exists_translate (w := fun _ : Empty => (0 : Dual F V)) hu
    (by simp [Set.range_eq_empty]) a
  exact card_pos.mpr ⟨t, mem_fiber.mpr h⟩

/-- Sums over two fibers agree whenever equal marked digits imply equal
summands across the two fibers. -/
theorem conditional_sum_eq (hu : LinearIndependent F u)
    (hd : Disjoint (span F (Set.range u)) (span F (Set.range w)))
    (a b : ι → F) (f : V → ℝ)
    (hf : ∀ x y, (∀ j, w j x = w j y) → (∀ i, u i x = a i) → (∀ i, u i y = b i) →
      f x = f y) :
    (∑ x ∈ fiber u a, f x) = ∑ y ∈ fiber u b, f y := by
  let _ : FiniteDimensional F V := Module.Finite.of_finite
  obtain ⟨t, ht, hw⟩ := exists_translate hu hd (fun i => b i - a i)
  have shift (x : V) (hx : x ∈ fiber u a) : x + t ∈ fiber u b := by
    refine mem_fiber.mpr fun i => ?_
    rw [map_add, mem_fiber.mp hx i, ht, add_sub_cancel]
  refine sum_nbij' (· + t) (· - t) shift ?_ (fun _ _ => add_sub_cancel_right ..)
    (fun _ _ => sub_add_cancel ..) ?_
  · intro y hy
    refine mem_fiber.mpr fun i => ?_
    rw [map_sub, mem_fiber.mp hy i, ht, sub_sub_cancel]
  · intro x hx
    refine hf x _ (fun j => ?_) (mem_fiber.mp hx) (mem_fiber.mp (shift x hx))
    rw [map_add, hw, add_zero]

theorem fiber_card_eq (hu : LinearIndependent F u) (a b : ι → F) :
    (fiber u a).card = (fiber u b).card := by
  have h := conditional_sum_eq (w := fun _ : Empty => (0 : Dual F V)) hu
    (by simp [Set.range_eq_empty])
    a b (fun _ => 1) (by intros; rfl)
  simpa using h

/-- Every statistic of the marked tuple has the same mean after conditioning
on an arbitrary unmarked assignment. In particular this applies after any
fixed per-digit bijections. -/
theorem conditional_mean_eq (hu : LinearIndependent F u)
    (hd : Disjoint (span F (Set.range u)) (span F (Set.range w)))
    (a : ι → F) (f : (κ → F) → ℝ) :
    (∑ x ∈ fiber u a, f (fun j => w j x)) / (fiber u a).card =
      (∑ x : V, f (fun j => w j x)) / Fintype.card V := by
  classical
  let digits (x : V) (i : ι) := u i x
  let S := univ.image digits
  have split (p : (κ → F) → ℝ) :
      ∑ x : V, p (fun j => w j x) =
        (S.card : ℝ) * ∑ x ∈ fiber u a, p (fun j => w j x) := by
    have hs (x : V) (hx : x ∈ univ) : digits x ∈ S := mem_image_of_mem digits hx
    rw [← sum_fiberwise_of_maps_to hs, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro b _
    have hb : univ.filter (fun x => digits x = b) = fiber u b := by
      ext x
      simp [funext_iff, digits]
    rw [hb]
    exact conditional_sum_eq hu hd b a _ (fun x y h _ _ => congrArg p (funext h))
  have hc : (Fintype.card V : ℝ) = S.card * ((fiber u a).card : ℝ) := by
    simpa using split (fun _ => 1)
  have hs : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨digits 0, mem_image_of_mem digits (mem_univ _)⟩).ne'
  rw [split f, hc, mul_div_mul_left _ _ hs]

end
end KiwiLean.P15c
