import KiwiLean.R552.TileBounds
import KiwiLean.R552.GraphGap

/-!
# Fixed-block discrepancy from a subquadratic edit distance

This is the transfer in ABSOLUTE §§3–4. The only stability information
required is that the number of wrong edges, divided by d², goes to zero.
All vacancy profiles and all coverage estimates are derived here.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology
namespace KiwiLean.R552.Profile

open Sparse
variable {q s : ℕ} [NeZero q] {d : ℕ → ℕ}
    (G : ∀ n, SimpleGraph (BlockVertices q (d n))) [∀ n, DecidableRel (G n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (d n))
    (hw : Tendsto (fun n => (wrong (G n) : ℝ) / (d n : ℝ)^2) atTop (𝓝 0))

include hd hreg hw

lemma regime_eventually (s : ℕ) :
    ∀ᶠ n in atTop, ready (G n) s (cutoff (wrong (G n)) (d n)) := by
  have hh := cutoff_small hd hw
  filter_upwards [hreg,hd.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop s),
    hh.eventually_lt_const (show (0 : ℝ) < 1 / 11 by norm_num)] with n hr hn hs he
  refine ⟨?_,?_,hs.trans (Nat.le_mul_of_pos_left _ (NeZero.pos q))⟩
  · rw [equal_additions (blockGraph_regular q (d n)) hr]
    exact wrong_bounded _
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at he
    exact_mod_cast he

theorem actual_counts (s : ℕ) :
    (Tile.data (fun n => tile (G n) s (cutoff (wrong (G n)) (d n)))
      hd (cutoff_small hd hw)).Counts (fun n => matchingPolynomial (G n)) := by
  refine ⟨Eventually.of_forall (fun n b hb => ?_),
    fun n => tail (wrong (G n)) (d n) (cutoff (wrong (G n)) (d n)),tail_negligible hd hw,?_⟩
  · rw [Tile.retained,coeff_matchingPolynomial]
    exact tiles_lower (G n) s _ hb
  · filter_upwards [regime_eventually G hd hreg hw s] with n hn
    rw [Tile.retained,coeff_matchingPolynomial,← matchingCount_blockGraph]
    exact tiles_upper (G n) hn

/-- Fixed q and fixed defect s; labelled blocks; no numerical profile,
site-wise estimates, or bounded-discrepancy condition assumed. -/
theorem subquadratic_gap
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → value (matchingPolynomial (G n)) x ≤
      value (matchingPolynomial (blockGraph q (d n))) x)
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (G n) (q*d n-s)) :
    Tendsto (fun n =>
      Real.log (value (matchingPolynomial (blockGraph q (d n))) (q * (d n : ℝ))) -
      Real.log (value (matchingPolynomial (G n)) (q * (d n : ℝ)))) atTop (𝓝 0) := by
  refine graph_gap G hd ?_ he hv (actual_counts G hd hreg hw s)
  refine Eventually.of_forall fun n => ?_
  simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  ring

#print axioms actual_counts
#print axioms subquadratic_gap
end KiwiLean.R552.Profile
