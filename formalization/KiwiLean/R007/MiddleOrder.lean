import KiwiLean.R007.MiddleClip

/-! # Exact completions of the buffered pair imply dominance -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w s n : ℕ} {M Q : ℝ}

def terminal (Q : ℝ) := reachCost Q * Q
def totalCost (Q : ℝ) := window + 2*terminal Q
def margin (Q : ℝ) := (2*Q+1)*(Q*(2*totalCost Q)) + 2*terminal Q

theorem margin_nonneg (hq : 1 ≤ Q) : 0 ≤ margin Q := by
  have := window_pos
  have := reachCost_pos hq
  have := zero_lt_one.trans_le hq
  unfold margin totalCost terminal
  positivity

theorem terminal_bound (hM : 0 < M) (hq : 1 ≤ Q) (hm : 0 < m)
    (hw : (w:ℝ) ≤ Q*m) {x : Fin w → ℕ} (hx : x ∈ calm hM m w (reachCost Q)) (k : ℕ) :
    |effect M m x k| ≤ factor m k * (terminal Q*√(m:ℝ)) := by
  have hs : √(w:ℝ) ≤ Q*√(m:ℝ) := by
    have := zero_lt_one.trans_le hq
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,hw.trans (mul_le_mul_of_nonneg_right
      (show Q ≤ Q^2 by nlinarith) (Nat.cast_nonneg _))⟩
  apply (calm_effect hM hm hx k).trans
  unfold terminal
  rw [mul_assoc (reachCost Q)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (reachCost_pos hq).le)
    (factor_nonneg _ _)

theorem net_bound (hM : 0 < M) (hq : 1 ≤ Q) (hm : 0 < m) (hw : (w:ℝ) ≤ Q*m)
    {u : ArrayPair m} {v : ArrayPair w}
    (hu : |net M u| ≤ window*√(m:ℝ)) (hx : v.1 ∈ calm hM m w (reachCost Q))
    (hy : v.2 ∈ calm hM m w (reachCost Q)) :
    |net M (extendPair u v)| ≤ totalCost Q*√(m:ℝ) := by
  have he : factor m (m+w) = 1 :=
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.le_add_right m w))
  rw [net_join]
  apply (abs_add_le ..).trans
  apply (add_le_add hu ((abs_add_le ..).trans (add_le_add
    (terminal_bound hM hq hm hw hx (m+w)) (terminal_bound hM hq hm hw hy (m+w))))).trans_eq
  rw [he,totalCost]
  ring

theorem margin_enough (hM : 0 < M) (hq : 1 ≤ Q) (hm : 0 < m)
    (hw : (w:ℝ) ≤ Q*m) (hs : (s:ℝ) ≤ Q*m)
    (hd : |((↑(m+w:ℕ)):ℝ)-↑(m+s:ℕ)| ≤ Q*(2*(totalCost Q*√(m:ℝ))))
    {x y : Fin m → ℕ} {z : Fin w → ℕ} {v : Fin s → ℕ} (k : ℕ)
    (hl : factor m k*(margin Q*√(m:ℝ)) ≤ effect M 0 x k - effect M 0 y k)
    (hz : z ∈ calm hM m w (reachCost Q)) (hv : v ∈ calm hM m s (reachCost Q)) :
    factor m k*((2*Q+1)*|((↑(m+w:ℕ)):ℝ)-↑(m+s:ℕ)|) ≤
      effect M 0 (Fin.append x z) k - effect M 0 (Fin.append y v) k := by
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by linarith : 0 ≤ 2*Q+1)) (factor_nonneg m k)
  rw [effect_join,effect_join]
  unfold margin at hl
  linarith only [hh,hl,abs_le.mp (terminal_bound hM hq hm hw hz k),
    abs_le.mp (terminal_bound hM hq hm hs hv k)]

theorem ordered (hm : 0 < m) (hm' : (m:ℝ) ≤ temperature n) (hq : 1 ≤ Q)
    (hr : temperature n ≤ Q*m) (hw : ((m+w:ℕ):ℝ) ≤ Q*m) (hs : ((m+s:ℕ):ℝ) ≤ Q*m)
    {u : ArrayPair m × ArrayPair m}
    (hu : u ∈ lead (temperature n) (margin Q) (window*√(m:ℝ)) m)
    {x : ArrayPair w} {y : ArrayPair s} (hx : x ∈ finished n Q u.1 w) (hy : y ∈ finished n Q u.2 s) :
    Dominates (DurfeeCode.mk (m+w) (extendPair u.1 x)).shape
      (DurfeeCode.mk (m+s) (extendPair u.2 y)).shape := by
  have hM := temperature_pos n
  have hp := zero_le_one.trans hq
  have he : sizeOfArrays (m+w) (extendPair u.1 x) = sizeOfArrays (m+s) (extendPair u.2 y) :=
    Eq.trans hx.1 (Eq.symm hy.1)
  have hw' : (w:ℝ) ≤ Q*m := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hw
  have hs' : (s:ℝ) ≤ Q*m := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hs
  have h1 := hw.trans (mul_le_mul_of_nonneg_left hm' hp)
  have h2 := hs.trans (mul_le_mul_of_nonneg_left hm' hp)
  have hd := near_sides hM hq
    (hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) hp))
    (hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) hp))
    (net_bound hM hq hm hw' hu.2.1 hx.2.1 hx.2.2)
    (net_bound hM hq hm hs' hu.2.2 hy.2.1 hy.2.2) he
  apply (pair_array_comparison ⟨m+w,extendPair u.1 x⟩ ⟨m+s,extendPair u.2 y⟩ he).mpr
  constructor
  · intro k hk
    exact beats_cut hM hm hm' (Nat.le_add_right _ _) (Nat.le_add_right _ _) hk hq h1 h2
      (clip_row _ _) (clip_row _ _)
      (margin_enough hM hq hm hw' hs' hd k (hu.1 k).1 hx.2.1 hy.2.1)
  intro k hk
  change k ≤ max (m+w) (m+s) at hk
  rw [max_comm] at hk
  rw [abs_sub_comm] at hd
  exact beats_cut hM hm hm' (Nat.le_add_right _ _) (Nat.le_add_right _ _) hk hq h2 h1
    (clip_col _ _) (clip_col _ _)
    (margin_enough hM hq hm hs' hw' hd k (hu.1 k).2 hy.2.2 hx.2.2)

#print axioms ordered
end KiwiLean.R007.Switch.Low.Middle
