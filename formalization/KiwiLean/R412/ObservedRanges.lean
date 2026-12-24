import KiwiLean.R412.SignedProfiles
import KiwiLean.R412.ProfileDensity

/-!
# R412: actual profile oscillations on finite labelled sets

The empty set costs zero. An increasing change of coordinates takes
the extrema to the new extrema, without any strict monotonicity.
The resulting markings have the exact observed raw widths.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X I : Type*}

def low (z : X) (F : Finset X) (f : X → ℝ) :=
  if h : F.Nonempty then F.inf' h f else f z

def high (z : X) (F : Finset X) (f : X → ℝ) :=
  if h : F.Nonempty then F.sup' h f else f z

def oscillation (F : Finset X) (f : X → ℝ) :=
  if h : F.Nonempty then F.sup' h f - F.inf' h f else 0

variable {F S : Finset X} {x : X} {f : X → ℝ}

theorem osc_eq (z : X) (F : Finset X) (f : X → ℝ) :
    oscillation F f = high z F f - low z F f := by
  by_cases h : F.Nonempty <;> simp [oscillation,high,low,h]

theorem low_le (z : X) (f : X → ℝ) (hx : x ∈ F) : low z F f ≤ f x := by
  simp only [low,dite_eq_left (show F.Nonempty from ⟨x,hx⟩)]
  exact inf'_le _ hx

theorem le_high (z : X) (f : X → ℝ) (hx : x ∈ F) : f x ≤ high z F f := by
  simp only [high,dite_eq_left (show F.Nonempty from ⟨x,hx⟩)]
  exact le_sup' _ hx

theorem low_realized (z : X) (f : X → ℝ) (h : F.Nonempty) :
    ∃ x ∈ F, low z F f = f x := by
  simpa only [low,dite_eq_left h] using F.exists_mem_eq_inf' h f

theorem high_realized (z : X) (f : X → ℝ) (h : F.Nonempty) :
    ∃ x ∈ F, high z F f = f x := by
  simpa only [high,dite_eq_left h] using F.exists_mem_eq_sup' h f

theorem low_high (z : X) (F : Finset X) (f : X → ℝ) : low z F f ≤ high z F f := by
  by_cases h : F.Nonempty
  · obtain ⟨x,hx⟩ := h
    exact (low_le z f hx).trans (le_high z f hx)
  · simp [low,high,h]

theorem osc_nonnegative (F : Finset X) (f : X → ℝ) : 0 ≤ oscillation F f := by
  by_cases h : F.Nonempty
  · obtain ⟨x,_⟩ := h
    rw [osc_eq x]
    exact sub_nonneg.mpr (low_high x F f)
  · simp [oscillation,h]

theorem osc_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ F, ∀ y ∈ F, f x - f y ≤ M) :
    oscillation F f ≤ M := by
  by_cases hn : F.Nonempty
  · let z := hn.choose
    obtain ⟨x,hx,he⟩ := high_realized z f hn
    obtain ⟨y,hy,he'⟩ := low_realized z f hn
    rw [osc_eq z,he,he']
    exact h x hx y hy
  · simpa only [oscillation,dite_eq_right hn] using hM

theorem sub_le_osc {y : X} (f : X → ℝ) (hx : x ∈ F) (hy : y ∈ F) :
    f x - f y ≤ oscillation F f := by
  rw [osc_eq x]
  exact sub_le_sub (le_high x f hx) (low_le x f hy)

theorem osc_post (z : X) (F : Finset X) (f : X → ℝ) {g : ℝ → ℝ} (hg : Monotone g) :
    oscillation F (g ∘ f) = g (high z F f) - g (low z F f) := by
  by_cases hn : F.Nonempty
  · apply le_antisymm
    · exact osc_le (sub_nonneg.mpr (hg (low_high z F f))) fun _ hx _ hy =>
        sub_le_sub (hg (le_high z f hx)) (hg (low_le z f hy))
    obtain ⟨x,hx,he⟩ := high_realized z f hn
    obtain ⟨y,hy,he'⟩ := low_realized z f hn
    rw [he,he']
    exact sub_le_osc (g ∘ f) hx hy
  · simp [oscillation,low,high,hn]

structure Family (I X : Type*) where
  labels : Finset I
  mass : I → ℝ
  points : I → Finset X
  nonnegative : ∀ i ∈ labels, 0 ≤ mass i

namespace Family

variable (A : Family I X)

def marking (z : X) (f : X → ℝ) : Marking I ℝ where
  labels := A.labels
  mass := A.mass
  lo i := low z (A.points i) f
  hi i := high z (A.points i) f

theorem budget (z : X) {M : ℝ}
    (h : ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) f ≤ M) :
    (A.marking z f).Budget M := by
  refine ⟨A.nonnegative, fun _ _ => low_high _ _ _,?_⟩
  simpa only [marking,osc_eq z] using h

end Family

end KiwiLean.R412.Threshold
