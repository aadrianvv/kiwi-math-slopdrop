import KiwiLean.R199.DyadicProjection

/-!
# A uniform finite-alphabet rounding threshold

Compactness is used only for the finite torus. For bounded word
length, every relation sufficiently close to −1 can simultaneously
be made exact in a common dyadic group. The resulting labels need
not approximate the original labels individually.
-/

namespace KiwiLean.R199.Dyadic

open Finset Filter
open scoped Topology
noncomputable section

private def words (M : ℕ) : ℕ → Finset (List (Fin M))
| 0 => {[]}
| k+1 => insert [] (univ.biUnion fun i => (words M k).image (List.cons i))

private theorem mem_words {K M : ℕ} {w : List (Fin M)} (h : w.length ≤ K) :
    w ∈ words M K := by
  induction K generalizing w with
  | zero => simp [words, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
  | succ k ih =>
    cases w with
    | nil => exact mem_insert_self _ _
    | cons i w =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ i,
        mem_image_of_mem _ (ih (Nat.le_of_succ_le_succ h))⟩)

private def eval {M : ℕ} (w : List (Fin M)) (x : Fin M → Circle) : ℂ :=
  (w.map (fun i => (x i : ℂ))).prod

private theorem eval_continuous {M : ℕ} (w : List (Fin M)) : Continuous (eval w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact (continuous_subtype_val.comp (continuous_apply i)).mul ih

theorem uniform (M K : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ z : Fin M → Circle,
      ∃ (r : ℕ) (g : Fin M → ℂ), 1 ≤ r ∧ (∀ i, g i ^ (2^r : ℕ) = 1) ∧
        ∀ w : List (Fin M), w.length ≤ K →
          ‖1 + (w.map (fun i => (z i : ℂ))).prod‖ ≤ t → (w.map g).prod = -1 := by
  by_contra! h
  choose x fail using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨a, φ, strict, lim⟩ := CompactSpace.tendsto_subseq x
  obtain ⟨r, g, pos, root, keeps⟩ := project a
  have small : Tendsto (fun n : ℕ => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp strict.tendsto_atTop
  have all : ∀ᶠ n in atTop, ∀ w ∈ words M K,
      ‖1 + eval w (x (φ n))‖ ≤ 1/((φ n:ℝ)+1) → (w.map g).prod = -1 := by
    refine (eventually_all_finset _).mpr ?_
    intro w _
    by_cases exactWord : eval w a = -1
    · exact Eventually.of_forall fun _ _ => keeps w exactWord
    have large : 0 < ‖1 + eval w a‖ :=
      norm_pos_iff.mpr (fun e => exactWord (eq_neg_of_add_eq_zero_right e))
    have conv : Tendsto (fun n => ‖1 + eval w (x (φ n))‖) atTop (𝓝 ‖1 + eval w a‖) :=
      (tendsto_const_nhds.add ((eval_continuous w).continuousAt.tendsto.comp lim)).norm
    filter_upwards [small.eventually_lt conv large] with n hn
    intro bound
    exact (hn.not_ge bound).elim
  obtain ⟨n, ok⟩ := all.exists
  obtain ⟨w, hw, good, no⟩ := fail (φ n) r g pos root
  exact no (ok w (mem_words hw) good)

end
end KiwiLean.R199.Dyadic
