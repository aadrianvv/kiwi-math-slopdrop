module

public import KiwiLean.P16a.TiltedColor
public import KiwiLean.P16a.TiltedMargin
public import KiwiLean.P16a.TiltedPieces
public import Mathlib.NumberTheory.Chebyshev

/-! Endpoint and density bounds used by the tilted construction. -/
@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real
open scoped Nat.Prime

/-- A Chebyshev bound valid simultaneously for all the endpoint bins. -/
theorem endpoint : ∀ᶠ n : ℕ in atTop, ∀ a : ℕ,
    log (log n)/2 ≤ (a:ℝ) → (π ⌊exp a⌋₊:ℝ) ≤ 10*exp a/a := by
  have hj : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)))
  filter_upwards [hj.eventually_ge_atTop (2*b)] with n hn a ha
  have hc := hb a (by linarith)
  rw [log_exp] at hc
  exact hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
      (exp_pos _).le) (Nat.cast_nonneg _))

/-- The uniform fiber estimate alone pays for the smaller of the two
endpoint counts, which is at most the square root of the ambient cutoff. -/
theorem endpoint_size : ∀ᶠ n : ℕ in atTop, ∀ m x : ℕ,
    exp (0.505*log n)/32 * exp (-4*log (log n)) ≤ (2:ℝ)*m → 4*min n.sqrt x ≤ m := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hl.eventually_ge_atTop 200000,
    hl.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/1600))]
    with n hn hl' hj m x hm
  rw [id_eq, norm_of_nonneg (by linarith : 0 ≤ log n),
    norm_of_nonneg (log_nonneg (by linarith : 1 ≤ log n))] at hj
  have hs : (n.sqrt:ℝ) ≤ exp (log n/2) := by
    have hh : exp (log n/2)^2 = n := by
      rw [sq, ← exp_add, add_halves, exp_log (by positivity)]
    have hb : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    exact le_of_sq_le_sq (hb.trans_eq hh.symm) (exp_pos _).le
  have he : 256 * (n.sqrt:ℝ) ≤ exp (0.505*log n) * exp (-4*log (log n)) := by
    calc
      _ ≤ exp 256 * exp (log n/2) :=
        mul_le_mul (by linarith [add_one_le_exp 256]) hs (Nat.cast_nonneg _) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith)
  have he' : 4*n.sqrt ≤ m := by
    exact_mod_cast (show 4*(n.sqrt:ℝ) ≤ m by linarith)
  exact (Nat.mul_le_mul_left 4 (min_le_left _ _)).trans he'

private lemma ratio {X K Y Z : ℝ} {k m : ℕ} (hk : 0 < k)
    (hm : exp Y/32 * exp Z ≤ 2*(m:ℝ)) (hk' : (k:ℝ) ≤ 10/exp (-K))
    (h : X+K+10 ≤ Y+Z) : exp X ≤ (m:ℝ)/k := by
  have he : 640 ≤ exp 10 := by
    have h₁ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 10
    rw [← exp_nat_mul] at h₂
    norm_num at h₂
    linarith
  rw [exp_neg, div_inv_eq_mul] at hk'
  rw [le_div_iff₀ (by positivity)]
  have he' : exp (X+K)*640 ≤ exp Y * exp Z := by
    refine le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le) ?_
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr h
  rw [exp_add] at he'
  linarith [mul_le_mul_of_nonneg_left hk' (exp_pos X).le]

/-- Combining the centered fiber estimate with the coloring cost gives
both density inequalities at the required growth factor. -/
theorem bounds {L J d U A B : ℝ} {r k m v w R ℓ : ℕ}
    (hJ : 10^6 ≤ J) (hL : L = exp J) (hd : J/2 ≤ d) (hd' : d ≤ L/6)
    (hu : U-J ≤ 3*sqrt (L*d))
    (hopt : ∀ p : ℕ, 3 ≤ p → U-J ≤ L/p+((p:ℝ)-2)*d) (hr : 3 ≤ r)
    (ha : B ≤ A) (hb : d+10000 ≤ B) (hk : 0 < k) (hv : 0 < v)
    (ha' : (v:ℝ) ≤ 10*exp A/A) (hw : (w:ℝ) ≤ 10*exp B/B)
    (hR : (R:ℝ) ≤ exp (d+11000)) (hℓ : 1000*d ≤ (ℓ:ℝ))
    (hm : exp (L-U)/32 * exp (-(r:ℝ)-(|A-L/r|+|B-L/r|)/200-40) ≤ 2*(m:ℝ))
    (hk' : (k:ℝ) ≤ 10/exp (-cost L d A B r)) :
    let ρ := exp (1+B/(200*d))
    2 ≤ ρ ∧ 2*(w:ℝ) < ρ^ℓ ∧ 4*ρ*(w:ℝ) ≤ colorBound m v k ∧
      16*(R:ℝ) ≤ colorBound m v k := by
  obtain ⟨hM,hD⟩ := margin hJ hL hd hd' hu hopt hr ha hb
  refine color hL hJ hd ha hb hr hM hD hk hv (ratio hk hm hk' ?_) ha' hw hR hℓ
  unfold cost
  linarith only [show 3 ≤ (r:ℝ) by exact_mod_cast hr]

end KiwiLean.P16a.Tilted
