import KiwiLean.P7a.Rows
import KiwiLean.P7a.Retention

/-! Saturation of the membership bound for the retained rectangles. -/

namespace KiwiLean.P7a
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S R : Finset V} {c q b ε D K : ℝ} {k : ℕ}

/-- A gap of at least D on the Y side forces nearly k+1 memberships per row. -/
private lemma membership_lower (H : Core G X Y S c) (cov : Covered G) (book : BookBound G b)
    (ret : Retained G X Y S R b ε D) (hM : misses G X Y ≤ D * (ε * size V))
    (hD : 0 < D) (he : 0 < ε) (hn : 0 < size V) (hs : (S.card : ℝ) ≤ K)
    (hscale : K * D ≤ ε * size V) (hb : 0 ≤ b)
    (hx : size V / 2 - 2 * (ε * size V) ≤ X.card)
    (gap : D ≤ (Y.card : ℝ) - k * (b + D) - S.card * D) :
    ((k : ℝ) + 1) * (size V / 2 - (4 + K) * (ε * size V)) ≤ ∑ v ∈ R, degOn G v X := by
  let g := (Y.card : ℝ) - k * (b + D) - S.card * D
  let j := (k : ℝ) + 1
  have hj : 0 ≤ j := by unfold j; positivity
  have hg : 0 < g := hD.trans_le gap
  have hE := mul_pos he hn
  have keep (v : V) (_ : v ∈ R) : degOn G v X ≤ ε * size V ∨ degOn G v Y ≤ b + D :=
    (le_or_gt _ _).imp_right fun h => thin_side book hM v h hD
  have hrow := row_bound H cov ret.sub hD.le (add_nonneg hb hD.le) hE.le ret.omit keep
    (k := k) hg.le
  have hmiss : misses G X Y ≤ g * (ε * size V) :=
    hM.trans (mul_le_mul_of_nonneg_right gap hE.le)
  have hc : j * (X.card - S.card * (D + ε * size V)) - (∑ v ∈ R, degOn G v X) ≤
      j * (ε * size V) := by
    apply (mul_le_mul_iff_left₀ hg).mp
    exact hrow.trans ((mul_le_mul_of_nonneg_left hmiss hj).trans_eq (by ring))
  have hs' := mul_le_mul_of_nonneg_right hs (add_nonneg hD.le hE.le)
  have hleft : size V / 2 - (4 + K) * (ε * size V) ≤
      X.card - S.card * (D + ε * size V) - ε * size V := by
    linarith only [hx, hs', hscale]
  exact (mul_le_mul_of_nonneg_left hleft hj).trans (by linarith only [hc])

/-- The gap to smaller values of |R|q forces equality. The total unused
capacity is then too small for even one retained X-side to have size ≤ εn. -/
theorem saturated (H : Core G X Y S c) (cov : Covered G) (book : BookBound G b)
    (ret : Retained G X Y S R b ε D) (hM : misses G X Y ≤ D * (ε * size V))
    (hD : 0 < D) (he : 0 < ε) (hn : 0 < size V) (hs : (S.card : ℝ) ≤ K) (hK : 1 ≤ K)
    (hscale : K * D ≤ ε * size V) (hb : 0 ≤ b) (hub : b ≤ q * size V / 2)
    (hx : size V / 2 - 2 * (ε * size V) ≤ X.card)
    (gap : D ≤ (Y.card : ℝ) - k * (b + D) - S.card * D)
    (cap : (R.card : ℝ) * q ≤ k + 1)
    (tiny : (((k : ℝ) + 1) * (4 + K) + K) * ε < q / 2)
    (sep : (R.card : ℝ) * q < k + 1 →
      (((k : ℝ) + 1) * (4 + K) + K) * ε < ((k : ℝ) + 1 - R.card * q) / 2) :
    (R.card : ℝ) * q = k + 1 ∧ ∀ v ∈ R, ε * size V < degOn G v X := by
  have lower := membership_lower H cov book ret hM hD he hn hs hscale hb hx gap
  let U := q * size V / 2 + ε * size V
  have unused (v : V) (hv : v ∈ R) : 0 ≤ U - degOn G v X :=
    sub_nonneg.mpr ((ret.left v hv).trans (add_le_add_left hub _))
  have hr : (R.card : ℝ) ≤ K := (Nat.cast_le.mpr (card_le_card ret.sub)).trans hs
  have herr : R.card * (ε * size V) ≤ K * (ε * size V) :=
    mul_le_mul hr le_rfl (mul_pos he hn).le (zero_le_one.trans hK)
  have total : (∑ v ∈ R, (U - degOn G v X)) ≤
      (((k : ℝ) + 1) * (4 + K) + K) * ε * size V -
        ((k : ℝ) + 1 - R.card * q) / 2 * size V := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold U
    linarith only [lower, herr]
  have heq : (R.card : ℝ) * q = k + 1 := by
    refine eq_of_le_of_not_lt cap ?_
    intro hlt
    have h := mul_lt_mul_of_pos_right (sep hlt) hn
    linarith only [h, (sum_nonneg unused).trans total]
  refine ⟨heq, fun v hv => ?_⟩
  have h := (single_le_sum unused hv).trans total
  rw [heq] at h
  unfold U at h
  linarith only [h, mul_lt_mul_of_pos_right tiny hn]

end KiwiLean.P7a
