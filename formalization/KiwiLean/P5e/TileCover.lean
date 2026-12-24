import KiwiLean.P5e.TileCharts
import KiwiLean.P5e.TileTail

/-! Uniform geometric bound on the number of spatial squares needed
for all charged points. The exponential rate is independent of the
path range W, the occupied set, and the short function. -/
namespace KiwiLean.P5e.Spatial.Tile
open Finset Visits Real Filter
open scoped Classical
noncomputable section

theorem cover {δ M : ℝ} {d R : ℕ} (hd : 0 < d) (hr : R = 2^d)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hM : 1 ≤ M) (k : ℕ) :
    ∃ b < log (R:ℝ), ∀ W : ℝ, ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (S : Set ℝ) (f : ℝ → ℝ), Short f →
        ∃ U : Finset Plane, (U.card:ℝ) ≤ C * exp (b*n) ∧
          ∀ x ∈ S, |x| ≤ W → charged S f δ R k n x →
            ∃ p ∈ U, InSquare (R^n) p (x,M*f x) := by
  obtain ⟨κ,A,hκ,hA,hb⟩ := many_bound hδ hu (fraction_pos hd)
  have he : log (R:ℝ) = d * log 2 := by rw [hr,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hp : 0 < log (R:ℝ) := by
    rw [he]
    exact mul_pos (by positivity) (log_pos (by norm_num))
  let b := (1-κ)*log (R:ℝ)
  refine ⟨b,mul_lt_of_lt_one_left hp (by linarith),?_⟩
  intro W
  obtain ⟨m,I,J,ho,hl,hrange⟩ := roots W (show (0:ℝ) < 2^k by positivity)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  let c := exp (log 2 * ((1-κ)*(m+(k+s):ℕ)))
  refine ⟨2*(A*c),by unfold c; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (m+(k+s))] with n hn
  intro S f hf
  let l := m+(k+s)+d*n
  let V := fun T ↦ centers S f δ M d l T
  have hn' : (2:ℝ)^((1-κ)*(l:ℝ)) = c * exp (b*n) := by
    unfold c b l
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← exp_add,he]
    push_cast
    ring_nf
  have hcard (T : Tile) : ((V T).card:ℝ) ≤ A*(c * exp (b*n)) := by
    refine le_trans (b := ((many S f δ (fraction d) l T).card:ℝ)) ?_ ?_
    · exact Nat.cast_le.mpr card_image_le
    · exact (hb S f hf l T).trans_eq (by rw [hn'])
  refine ⟨V I ∪ V J,?_,?_⟩
  · have hh : (((V I ∪ V J).card):ℝ) ≤ (((V I).card + (V J).card:ℕ):ℝ) :=
      Nat.cast_le.mpr (card_union_le (V I) (V J))
    rw [Nat.cast_add] at hh
    exact (hh.trans (add_le_add (hcard I) (hcard J))).trans_eq (by ring)
  intro x hx hw hc
  exact charged_square hf hM hs.le hr hd hn ho hl (hrange x hw).1 (hrange x hw).2 hx hc

#print axioms cover
end
end KiwiLean.P5e.Spatial.Tile