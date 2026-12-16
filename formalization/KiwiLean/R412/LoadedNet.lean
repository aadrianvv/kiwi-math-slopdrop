import KiwiLean.R412.ObservedRanges

/-!
# R412: the integrated load on one net

Construct the very same oriented net used by the quotient estimates.
Bounds use the actual observed range of each profile, rather than a
sum of uniform envelopes. The local form takes any subfamily whose
points are confined to the set under consideration.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Threshold

structure RawNet (X J : Type*) where
  value : J → X → ℝ
  left : X
  right : X
  norm : ℝ
  norm_ge : 1 ≤ norm
  lo : ∀ j x, value j left ≤ value j x
  hi : ∀ j x, value j x ≤ value j right

namespace Family

variable {X J I : Type*} (A : Family I X) (W : RawNet X J) {s ε : ℝ}

def dyed (z : X) (f : X → ℝ) (s ε K : ℝ) : X → ℝ :=
  (A.marking z f).beta s ε K ∘ f

def net (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) : Net X J where
  beta j := A.dyed W.left (W.value j) s ε K
  left := W.left
  right := W.right
  norm := W.norm
  norm_ge := W.norm_ge
  lo j x := (A.marking W.left (W.value j)).beta_mono hs he K (W.lo j x)
  hi j x := (A.marking W.left (W.value j)).beta_mono hs he K (W.hi j x)

theorem dyed_load (z : X) (f : X → ℝ) (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ)
    {U : Finset I} (hu : U ⊆ A.labels) {x y : ℝ} (hxy : x ≤ y)
    (hl : ∀ i ∈ U, x ≤ low z (A.points i) f)
    (hr : ∀ i ∈ U, high z (A.points i) f ≤ y) :
    ∑ i ∈ U, A.mass i * oscillation (A.points i) (A.dyed z f s ε K) ≤
      (100*K/ε) * ((A.marking z f).beta s ε K y - (A.marking z f).beta s ε K x) := by
  let D := A.marking z f
  have hd (i : I) := osc_post z (A.points i) f ((A.marking z f).beta_mono hs he K)
  simp only [dyed,hd]
  exact D.profile_load (l := D.lo) (r := D.hi) hs (show -ε/10 ≤ ε/10 by linarith)
    A.nonnegative hu hxy (fun i hi => ⟨hl i hi,le_rfl⟩) (fun i hi => ⟨hr i hi,le_rfl⟩) _

theorem local_load (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) (j : J)
    {U : Finset I} (hu : U ⊆ A.labels) (S : Finset X)
    (hh : ∀ i ∈ U, (A.points i).Nonempty ∧ A.points i ⊆ S) :
    let N := A.net W hs he K
    ∑ i ∈ U, A.mass i * oscillation (A.points i) (N.beta j) ≤
      (100*K/ε) * oscillation S (N.beta j) := by
  let f := W.value j
  have hh' := (A.marking W.left f).beta_mono hs he K
  change _ ≤ (100*K/ε) * oscillation S ((A.marking W.left f).beta s ε K ∘ f)
  rw [osc_post W.left S f hh']
  refine A.dyed_load _ _ hs he K hu (low_high _ _ _) ?_ ?_
  · intro i hi
    obtain ⟨x,hx,hx'⟩ := low_realized W.left f (hh i hi).1
    rw [hx']
    exact low_le _ _ ((hh i hi).2 hx)
  · intro i hi
    obtain ⟨x,hx,hx'⟩ := high_realized W.left f (hh i hi).1
    rw [hx']
    exact le_high _ _ ((hh i hi).2 hx)

theorem full_load (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) (j : J) :
    let N := A.net W hs he K
    ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (N.beta j) ≤
      (100*K/ε) * (N.beta j N.right - N.beta j N.left) := by
  refine A.dyed_load W.left (W.value j) hs he K (Finset.Subset.refl _)
    (x := W.value j W.left) (y := W.value j W.right) (W.lo j W.right) ?_ ?_
  · intro i _
    by_cases h : (A.points i).Nonempty
    · obtain ⟨x,_,hx⟩ := low_realized W.left (W.value j) h
      rw [hx]
      exact W.lo _ _
    · simp [low,h]
  · intro i _
    by_cases h : (A.points i).Nonempty
    · obtain ⟨x,_,hx⟩ := high_realized W.left (W.value j) h
      rw [hx]
      exact W.hi _ _
    · simpa only [high,dite_eq_right h] using W.hi j W.left

end Family

end KiwiLean.R412.Threshold
