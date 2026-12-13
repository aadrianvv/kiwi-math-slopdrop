module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Iterating the logarithmic density drift

A finite splitting tree describes the law along a uniform spatial position.
The branching probabilities may depend on the entire history. The induction
uses Jensen on the conditional means, without requiring a common probability
space for different subtrees.
-/

@[expose] public section

namespace KiwiLean.P5a

open Real

/-- A stopped tree with starting width `w`, density `D`, and mean terminal
density `F`. At a split, the index includes both the outcome of the split and
the choice of a uniform child. `W` is the original width throughout the tree. -/
inductive Iteration (d c W : ℝ) : ℝ → ℝ → ℝ → Prop where
  | freeze {w D : ℝ} (hw : 0 < w) (hD : 0 ≤ D)
      (stop : D < d ∨ (log W) ^ (3 / 2 : ℝ) ≤ D ∨ w ≤ √W) :
      Iteration d c W w D D
  | split {ι : Type} [Fintype ι] {a k D : ℝ} {p X F : ι → ℝ}
      (ha : 0 < a) (hk : 1 ≤ k) (hd : d ≤ D) (hD : D < (log W) ^ (3 / 2 : ℝ))
      (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1) (hX : ∀ i, X i ≤ 2 * D)
      (drift : D ^ (2 / 3 : ℝ) + c * log k ≤ ∑ i, p i * X i ^ (2 / 3 : ℝ))
      (inv : (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹)
      (child : ∀ i, Iteration d c W a (X i) (F i)) :
      Iteration d c W (k * a) D (∑ i, p i * F i)

namespace Iteration

variable {d c W w D F : ℝ}

/-- The constant in the lower bound for expected terminal density. -/
noncomputable def gain (c : ℝ) : ℝ := (3 * c / 16) ^ (3 / 2 : ℝ)

theorem gain_pos (hc : 0 < c) : 0 < gain c := by
  unfold gain
  positivity

theorem nonneg (h : Iteration d c W w D F) : 0 ≤ F := by
  induction h with
  | freeze _ hD _ => exact hD
  | split _ _ _ _ hp _ _ _ _ _ ih =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ih i)

/-- The same cap holds for the mean score as for each terminal density. -/
theorem upper (h : Iteration d c W w D F) (hD : D ≤ 2 * (log W) ^ (3 / 2 : ℝ)) :
    F ≤ 2 * (log W) ^ (3 / 2 : ℝ) := by
  induction h with
  | freeze => exact hD
  | @split ι _ a k D p X F _ _ _ hcap hp hone hX _ _ _ ih =>
    calc
      _ ≤ ∑ i, p i * (2 * (log W) ^ (3 / 2 : ℝ)) := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih i ((hX i).trans (by linarith))) (hp i)
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

private theorem jensen {ι : Type*} [Fintype ι] {p F : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1) (hF : ∀ i, 0 ≤ F i) :
    (∑ i, p i * F i ^ (2 / 3 : ℝ)) ≤ (∑ i, p i * F i) ^ (2 / 3 : ℝ) := by
  have he (i : ι) : (F i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = F i := by
    rw [← Real.rpow_mul (hF i)]
    norm_num
  have hx := (convexOn_rpow (p := (3 / 2 : ℝ)) (by norm_num)).map_sum_le
    (fun i _ => hp i) hone
    (p := fun i => F i ^ (2 / 3 : ℝ)) (fun i _ => Real.rpow_nonneg (hF i) _)
  simp only [smul_eq_mul, he] at hx
  have hy := (Real.le_rpow_inv_iff_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.rpow_nonneg (hF i) (2 / 3 : ℝ)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hF i))
    (show (0 : ℝ) < 3 / 2 by norm_num)).mpr hx
  norm_num at hy
  exact hy

/-- The remaining drift budget is paid for by the inverse density at low
stops, by the density at high stops, and vanishes at width stops. -/
private theorem stop_bound (hd : 0 < d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hW : 1 ≤ W) (hw : 0 < w) (hw' : w ≤ W) (hD : 0 ≤ D)
    (stop : D < d ∨ (log W) ^ (3 / 2 : ℝ) ≤ D ∨ w ≤ √W) :
    D ^ (2 / 3 : ℝ) + c * (log w - log W / 2) -
      (c * log W / 2 * d) * (max d D)⁻¹ ≤ 2 * D ^ (2 / 3 : ℝ) := by
  have hL := Real.log_nonneg hW
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hw hw') hc
  have hpow := Real.rpow_nonneg hD (2 / 3 : ℝ)
  have hsub : 0 ≤ (c * log W / 2 * d) * (max d D)⁻¹ := by positivity
  rcases stop with hlo | hhi | hs
  · rw [max_eq_left hlo.le, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    linarith
  · have he := Real.rpow_le_rpow (Real.rpow_nonneg hL _) hhi
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [← Real.rpow_mul hL, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at he
    linarith [mul_le_mul_of_nonneg_right hc' hL]
  · have hl := Real.log_le_log hw hs
    rw [Real.log_sqrt (by linarith : 0 ≤ W)] at hl
    linarith [mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hl)]

/-- A single estimate packages the logarithmic drift and the inverse
supermartingale. This permits different stopping times in every branch. -/
theorem potential (h : Iteration d c W w D F) (hd : 0 < d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hW : 1 ≤ W) (hw : w ≤ W) :
    D ^ (2 / 3 : ℝ) + c * (log w - log W / 2) -
      (c * log W / 2 * d) * (max d D)⁻¹ ≤ 2 * F ^ (2 / 3 : ℝ) := by
  induction h with
  | freeze hw₀ hD stop => exact stop_bound hd hc hc' hW hw₀ hw hD stop
  | @split ι _ a k D p X F ha hk hdD _ hp hone _ drift inv child ih =>
    have haw : a ≤ W := (le_mul_of_one_le_left ha.le hk).trans hw
    have hL := Real.log_nonneg hW
    have hi := mul_le_mul_of_nonneg_left inv
      (show 0 ≤ c * log W / 2 * d by positivity)
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (ih i haw) (hp i)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    have const (b : ℝ) : ∑ i, p i * b = b := by rw [← Finset.sum_mul, hone, one_mul]
    have pull (b : ℝ) (f : ι → ℝ) :
        ∑ i, p i * (b * f i) = b * ∑ i, p i * f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [const, const, pull (c * log W / 2 * d) (fun i => (max d (X i))⁻¹),
      pull 2 (fun i => F i ^ (2 / 3 : ℝ))] at hs
    rw [Real.log_mul (by linarith : k ≠ 0) ha.ne', max_eq_right hdD]
    linarith only [hs, drift, hi, jensen hp hone fun i => (child i).nonneg]

/-- Starting at density at least `4d` recovers a fixed fraction of the
target density at the root of the splitting tree. -/
theorem lower (h : Iteration d c W W D F) (hd : 0 < d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hW : 1 ≤ W) (hD : 4 * d ≤ D) :
    gain c * (log W) ^ (3 / 2 : ℝ) ≤ F := by
  have hl := Real.log_nonneg hW
  have hD₀ : 0 < D := by linarith
  have hb := h.potential hd hc hc' hW le_rfl
  rw [max_eq_right (by linarith : d ≤ D)] at hb
  have hi : d * D⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hD₀).mpr (by linarith)
  have hmain : 3 * c / 16 * log W ≤ F ^ (2 / 3 : ℝ) := by
    linarith only [hb, Real.rpow_nonneg hD₀.le (2 / 3 : ℝ),
      mul_le_mul_of_nonneg_left hi (show 0 ≤ c * log W by positivity)]
  have hr := Real.rpow_le_rpow (by positivity) hmain (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rw [Real.mul_rpow (by positivity) hl, ← Real.rpow_mul h.nonneg,
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hr
  exact hr

/-- Transfer the mean estimate to a positive probability for a capped score.
`S` denotes the score divided by the root width. The score distribution can
be on a different space from the random spatial path. -/
theorem tail (h : Iteration d c W W D F) (hd : 0 < d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hW : 1 < W) (hD : 4 * d ≤ D)
    {Ω : Type*} [Fintype Ω] (q S : Ω → ℝ) (hq : ∀ i, 0 ≤ q i) (hone : ∑ i, q i = 1)
    (hcap : ∀ i, S i ≤ 2 * (log W) ^ (3 / 2 : ℝ)) (hmean : F ≤ ∑ i, q i * S i) :
    gain c / 4 ≤ ∑ i, if gain c / 2 * (log W) ^ (3 / 2 : ℝ) ≤ S i then q i else 0 := by
  let M := (log W) ^ (3 / 2 : ℝ)
  have hM : 0 < M := Real.rpow_pos_of_pos (Real.log_pos hW) _
  have hgain : 0 ≤ gain c := by unfold gain; positivity
  have hpoint (i : Ω) : q i * S i ≤ q i * (gain c / 2 * M) +
      (if gain c / 2 * M ≤ S i then q i else 0) * (2 * M) := by
    split
    · exact (mul_le_mul_of_nonneg_left (hcap i) (hq i)).trans
        (le_add_of_nonneg_left (mul_nonneg (hq i) (by positivity)))
    · rename_i ht
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (hq i)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hone, one_mul] at hs
  have hlow : gain c * M ≤ _ := (h.lower hd hc hc' hW.le hD).trans (hmean.trans hs)
  apply le_of_mul_le_mul_right _ hM
  change gain c / 4 * M ≤ (∑ i, if gain c / 2 * M ≤ S i then q i else 0) * M
  linarith only [hlow]

end Iteration

end KiwiLean.P5a
