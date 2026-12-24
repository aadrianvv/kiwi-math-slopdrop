import KiwiLean.P7a.Rows
import KiwiLean.P7a.Retention

/-! The product estimate for missing crossing pairs in the reciprocal case. -/

namespace KiwiLean.P7a
open Finset

/-- Count rows with at most `k` retained memberships, and multiply by the
number of columns they miss. The constant `C` absorbs the discarded sides,
the additive errors in the retained sides and the exceptional set. -/
theorem product_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y S R : Finset V}
    {c b ε D K C : ℝ} {k : ℕ}
    (H : Core G X Y S c) (cov : Covered G) (book : BookBound G b)
    (ret : Retained G X Y S R b ε D) (hM : misses G X Y ≤ D * (ε * size V))
    (hD : 0 < D) (hb : 0 ≤ b) (hs : (S.card:ℝ) ≤ K) (hC : K + 2*K*D + k*D ≤ C)
    (hx : ∀ v ∈ R, ε * size V < degOn G v X)
    (hy : ∀ v ∈ R, ε * size V < degOn G v Y)
    (gap : C ≤ size V/2 - k*b - ((X.card:ℝ)-Y.card)/2) :
    (size V/2 + ((X.card:ℝ)-Y.card)/2 - R.card*b/((k:ℝ)+1) - C) *
    (size V/2 - ((X.card:ℝ)-Y.card)/2 - k*b - C) ≤ misses G X Y := by
  let L := size V/2 + ((X.card:ℝ)-Y.card)/2 - R.card*b/((k:ℝ)+1) - C
  let U := size V/2 - ((X.card:ℝ)-Y.card)/2 - k*b - C
  have hu : 0 ≤ U := by unfold U; linarith only [gap]
  rcases le_total L 0 with hl | hl
  · exact (mul_nonpos_of_nonpos_of_nonneg hl hu).trans (misses_nonneg G X Y)
  have hK := (Nat.cast_nonneg (α := ℝ) S.card).trans hs
  have hSD := mul_le_mul_of_nonneg_right hs hD.le
  have hRD := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card ret.sub)).trans hs) hD.le
  have hcol : U ≤ Y.card - k*(b+D) - S.card*D := by
    unfold U
    linarith only [H.total, hC, hSD, hs, hK, mul_nonneg hK hD.le]
  have hrow := row_bound H cov ret.sub hD.le (add_nonneg hb hD.le) (le_refl 0) ret.omit
    (fun v hv => Or.inr (thin_side book hM v (hx v hv) hD)) (hu.trans hcol)
  have hM' := (misses_comm G Y X).trans_le hM
  have hsum := sum_le_card_nsmul R (fun v => degOn G v X) (b+D)
    (fun v hv => thin_side book hM' v (hy v hv) hD)
  rw [nsmul_eq_mul] at hsum
  have hj : 0 < (k:ℝ)+1 := by positivity
  have hshift : size V/2 + ((X.card:ℝ)-Y.card)/2 - C ≤ X.card - S.card*D - R.card*D := by
    linarith only [H.total, hC, hSD, hRD, hs, hK, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hD.le]
  have hleft : ((k:ℝ)+1)*L ≤
      ((k:ℝ)+1)*(X.card - S.card*(D+0)) - ∑ v ∈ R, degOn G v X := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hshift hj.le, hsum,
      mul_div_cancel₀ ((R.card:ℝ)*b) hj.ne',
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_nonneg (Nat.cast_nonneg R.card) hD.le)]
  apply (mul_le_mul_iff_right₀ hj).mp
  rw [← mul_assoc]
  exact (mul_le_mul hleft hcol hu ((mul_nonneg hj.le hl).trans hleft)).trans hrow

end KiwiLean.P7a
