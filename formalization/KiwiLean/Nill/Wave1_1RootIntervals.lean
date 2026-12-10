import KiwiLean.Nill.Wave1_1EulerianRoots
import KiwiLean.Nill.Wave1_1SimpleRootSign
import Mathlib.Data.Finset.Prod

open Polynomial Set
open scoped Polynomial
namespace KiwiLean.Wave1_1

theorem exists_pos_below_finite {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ > (0 : ℝ), ∀ i ∈ s, δ < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨r, hr, hrt⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min r (f a/2), lt_min hr (by have := hf a (Finset.mem_insert_self _ _); positivity), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (min_le_right _ _).trans_lt (by
        have := hf i (Finset.mem_insert_self _ _)
        linarith)
    · exact (min_le_left _ _).trans_lt (hrt i hi)

theorem eulerian_negative_root_intervals (d : ℕ) (hd : 0 < d) :
    ∃ (s : Finset ℝ) (h : ℝ),
      s.card+1 = d ∧ 0 < h ∧
      (∀ x ∈ s, x+h < 0 ∧
        (shiftedEulerian d).eval (x-h) * (shiftedEulerian d).eval (x+h) < 0) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (Ioc (x-h) (x+h)) (Ioc (y-h) (y+h)) := by
  classical
  obtain ⟨s₀, hs₀, h0, hroots⟩ := eulerian_distinct_roots d hd
  let s := s₀.erase 0
  have hs : s.card+1 = d := (Finset.card_erase_add_one h0).trans hs₀
  have hn (x : ℝ) (hx : x ∈ s) : x < 0 :=
    lt_of_le_of_ne (hroots x (Finset.mem_of_mem_erase hx)).1 (Finset.ne_of_mem_erase hx)
  have hsmall (x : ℝ) (hx : x ∈ s) : ∃ ε > (0 : ℝ), ∀ h : ℝ, 0 < h → h < ε →
      (shiftedEulerian d).eval (x-h) * (shiftedEulerian d).eval (x+h) < 0 := by
    have hz := (hroots x (Finset.mem_of_mem_erase hx)).2
    exact simple_root_opposite_signs _ _ hz (eulerian_derivative_ne_zero_at_root d hd hz)
  choose rad hrad hsgn using hsmall
  let f (x : ℝ) := if hx : x ∈ s then min (rad x hx) (-x) else 1
  obtain ⟨h₁, hh₁, H₁⟩ := exists_pos_below_finite s f (fun x hx => by
    simp only [f, dite_eq_left hx]
    exact lt_min (hrad x hx) (neg_pos.mpr (hn x hx)))
  let pairs := (s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2)
  obtain ⟨h₂, hh₂, H₂⟩ := exists_pos_below_finite pairs (fun xy => |xy.1-xy.2|/3)
    (fun xy hxy => by
      have hne := (Finset.mem_filter.mp hxy).2
      have H := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity)
  let h := min h₁ h₂
  have hh : 0 < h := lt_min hh₁ hh₂
  refine ⟨s, h, hs, hh, ?_, ?_⟩
  · intro x hx
    have H := (min_le_left h₁ h₂).trans_lt (H₁ x hx)
    simp only [f, dite_eq_left hx, lt_min_iff] at H
    exact ⟨by linarith [H.2], hsgn x hx _ hh H.1⟩
  · intro x hx y hy hne
    have hp : (x,y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hne⟩
    have H : h < |x-y|/3 := (min_le_right h₁ h₂).trans_lt (H₂ _ hp)
    rw [Set.disjoint_left]
    intro z hz hz'
    have habs : |x-y| ≤ 2*h := by
      apply abs_le.mpr
      exact ⟨by linarith [hz.2, hz'.1], by linarith [hz.1, hz'.2]⟩
    linarith

#print axioms eulerian_negative_root_intervals
end KiwiLean.Wave1_1


