import KiwiLean.R412.QuotientProfiles

/-!
# R412 §5: unwrapping a ball and charging exceptional labels

A ball in the quotient sees at most two short linear pieces of one
oriented net. A label whose normalized sum oscillates by at most half
a period cannot be split between them. The exceptional labels are paid
for once at each net by the integrated load bound.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

/-- Abstract integrated-load charge, with K equal to 100K₀/ε in §5. -/
theorem exceptional_weight {A : Type*} (F : Finset A) (weight osc : A → ℝ)
    {P K : ℝ} (hP : 0 < P) (hw : ∀ a ∈ F, 0 ≤ weight a)
    (ho : ∀ a ∈ F, 0 ≤ osc a) (hload : ∑ a ∈ F, weight a * osc a ≤ K*P) :
    ∑ a ∈ F with P/2 < osc a, weight a ≤ 2*K := by
  let E := F.filter fun a => P/2 < osc a
  change ∑ a ∈ E, weight a ≤ 2*K
  apply le_of_mul_le_mul_right _ (show 0 < P/2 by linarith)
  calc
    _ = ∑ a ∈ E, weight a * (P/2) := sum_mul _ _ _
    _ ≤ ∑ a ∈ E, weight a * osc a := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      exact mul_le_mul_of_nonneg_left he.le (hw a ha')
    _ ≤ ∑ a ∈ F, weight a * osc a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a ha _ => mul_nonneg (hw a ha) (ho a ha))
    _ ≤ K*P := hload
    _ = _ := by ring

namespace Net

private theorem same_arc {a b c P t : ℝ} (ht : 0 ≤ t) (hp : 4*t < P)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P)
    (hc : 0 ≤ c) (hc' : c ≤ P)
    (hx : min |a-c| (P-|a-c|) ≤ t) (hy : min |b-c| (P-|b-c|) ≤ t)
    (he : |a-c| ≤ t ↔ |b-c| ≤ t) : |a-b| ≤ 2*t := by
  by_cases hn : |a-c| ≤ t
  · have := he.mp hn
    have hh := abs_sub_le a c b
    rw [abs_sub_comm c b] at hh
    linarith
  have ha'' := (min_le_iff.mp hx).resolve_left hn
  have hb'' := (min_le_iff.mp hy).resolve_left (mt he.mpr hn)
  rcases le_total a c with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha''
    rcases le_total b c with h'|h'
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at hb''
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hb''
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha''
    rcases le_total b c with h'|h'
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at hb''
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hb''
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

private theorem short_same_arc {a b c P t : ℝ} (hp : 4*t < P)
    (hx : min |a-c| (P-|a-c|) ≤ t) (hy : min |b-c| (P-|b-c|) ≤ t)
    (he : |a-b| ≤ P/2) : |a-c| ≤ t ↔ |b-c| ≤ t := by
  constructor
  · intro hn
    by_contra hb
    have := (min_le_iff.mp hy).resolve_left hb
    have hh := abs_sub_le b a c
    rw [abs_sub_comm b a] at hh
    linarith
  · intro hn
    by_contra ha
    have := (min_le_iff.mp hx).resolve_left ha
    linarith [abs_sub_le a b c]

variable {X J : Type*} [Fintype J] (N : Net X J)

/-- Split a ball into at most two classes with controlled oscillation,
without cutting any nonexceptional label. With t = 6b·radius this
is the unwrapping step in the quotient density argument. -/
theorem unwrap_ball (S : Set X) (hn : S.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ S, ∀ y ∈ S, N.comparison x y t) :
    ∃ color : X → Bool,
      (∀ x ∈ S, ∀ y ∈ S, |N.gamma x - N.gamma y| ≤ N.period/2 → color x = color y) ∧
      ∀ x ∈ S, ∀ y ∈ S, color x = color y →
        |N.gamma x - N.gamma y| ≤ 4*t ∧
          ∀ j, |N.beta j x - N.beta j y| ≤ 4*N.norm*t := by
  rcases le_or_gt N.period (4*t) with hp|hp
  · refine ⟨fun _ => false,fun _ _ _ _ _ => rfl,?_⟩
    intro x _ y _ _
    have hx := N.gamma_le x
    have hy := N.gamma_le y
    have hx' := N.gamma_nonneg x
    have hy' := N.gamma_nonneg y
    refine ⟨abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩,fun j => (N.beta_range x y j).trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hp N.norm_pos.le]
  obtain ⟨z,hz⟩ := hn
  have hc (x : X) (hx : x ∈ S) := N.circular (h x hx z hz)
  refine ⟨fun x => decide (|N.gamma x - N.gamma z| ≤ t),?_,?_⟩
  · intro x hx y hy he
    exact decide_eq_decide.mpr (short_same_arc hp (hc _ hx) (hc _ hy) he)
  · intro x hx y hy he
    have hgap := same_arc ht hp (N.gamma_nonneg x) (N.gamma_le x) (N.gamma_nonneg y)
      (N.gamma_le y) (N.gamma_nonneg z) (N.gamma_le z) (hc _ hx) (hc _ hy)
      (decide_eq_decide.mp he)
    obtain ⟨h₁,h₂⟩ := N.profile_seven (h x hx y hy) (by linarith)
    refine ⟨by linarith,fun j => (h₂ j).trans ?_⟩
    nlinarith [mul_nonneg N.norm_pos.le ht]

end Net

end KiwiLean.R412
