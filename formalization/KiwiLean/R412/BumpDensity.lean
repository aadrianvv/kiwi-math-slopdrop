import KiwiLean.R412.BumpInterval

/-!
# R412: the short-window density of one entire partition

A single deletion serves all colors in the same patch. Although the
witnesses may use different bump coordinates, any two of their final
intervals lie in a window of width at most the test set's diameter.
There is no multiplicative loss for the number of cells.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Patch
open Threshold

variable {X Y I : Type*} [Fintype X] {P : Patch X Y} {A : Family I X} {z : X}
  {θ s B R w : ℝ} {S : Finset X}

theorem partition_span (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (hd : ∀ j, ∀ x ∈ S, ∀ y ∈ S,
      |P.value A z θ B s j x - P.value A z θ B s j y| ≤ w)
    {j k : Y} {x y t : X} (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S)
    (hp : 0 < P.value A z θ B s j y) :
    P.value A z θ B s k t - P.value A z θ B s j x ≤ w := by
  by_cases he : j = k
  · subst k
    exact (le_abs_self _).trans (hd j t ht x hx)
  · have hn := (P.value_positive A z hθ hs hp).2.1
    have hu := (le_abs_self _).trans (hd k t ht y hy)
    rw [P.value_zero A z hθ hs B (.inl (fun h => he (hn.symm.trans h))),sub_zero] at hu
    exact (sub_le_self _ (P.value_nn A z hθ hs B j x)).trans hu

theorem partition_density (hθ : 0 ≤ θ) (hs : 0 < s) (hB : 0 ≤ B) (hR : 0 < R)
    (hw : 0 ≤ w) {U : Finset I} (hU : U ⊆ A.labels)
    (hd : ∀ j, ∀ x ∈ S, ∀ y ∈ S,
      |P.value A z θ B s j x - P.value A z θ B s j y| ≤ w)
    {f : I → Y} {l r : I → X} (hl : ∀ i ∈ U, l i ∈ S) (hr : ∀ i ∈ U, r i ∈ S)
    (h : ∀ i ∈ U, P.Jump A z θ B s R i (f i) (l i) (r i)) :
    ∑ i ∈ U, A.mass i ≤ B*w/R := by
  rcases U.eq_empty_or_nonempty with rfl|hn
  · rw [sum_empty]
    positivity
  let a := fun i => P.raw θ (f i) (l i)
  choose! b hb using fun i hi => (h i hi).retained_interval hθ hs hR
  obtain ⟨i,hi,hmin⟩ := U.exists_min_image a hn
  obtain ⟨k,hk,hmax⟩ := U.exists_max_image b hn
  let D := P.marks A z θ
  have he (d : I) (hd : d ∈ U) :
      D.profile 0 θ B s (a d) = P.value A z θ B s (f d) (l d) := (h d hd).lower_eq.symm
  have hf (d : I) (hd : d ∈ U) :
      D.profile 0 θ B s (b d) = P.value A z θ B s (f d) (r d) := (hb d hd).2.2.2
  have hspan : D.profile 0 θ B s (b k) - D.profile 0 θ B s (a i) ≤ w := by
    rw [hf k hk,he i hi]
    exact partition_span hθ hs.le hd (hl i hi) (hr i hi) (hr k hk) ((h i hi).upper_pos hθ hs.le hR)
  have hc (d : I) (hd : d ∈ U) :
      R ≤ D.profile 0 θ B s (b d) - D.profile 0 θ B s (a d) := by
    rw [hf d hd,he d hd]
    exact (h d hd).jump
  refine le_trans (D.charged_mass (l := a) (r := b) hs.le hθ A.nonnegative hU
    ((hmin k hk).trans (hb k hk).2.1) (fun d hd => ⟨hmin d hd,(hb d hd).1⟩)
    (fun d hd => ⟨hmax d hd,(hb d hd).2.2.1⟩) hR hc) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspan hB) hR.le

end KiwiLean.R412.Bump.Patch
