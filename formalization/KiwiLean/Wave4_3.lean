module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Wave 4.3: the exact half bound in the recursive mass model.
This module checks the sharp polynomial estimate and the full recursive
induction. The identification with induced copies in an arbitrary rooted
topological host is not formalized here. -/

namespace KiwiLean.Wave4_3
noncomputable section

def core (t z : ℝ) : ℝ :=
  5/16 + (9/2)*t + 8*t^2 + 4*t^3 - 4*t*(3/4+t*(1-z))^2*z*(4-z)

private theorem patch00 (X Y : ℝ) (hx : 0 ≤ X) (hx' : X ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ 1) :
    0 ≤ core ((0+X)/8) (1+3*(0+Y)/2) := by
  have hX : 0 ≤ 1-X := sub_nonneg.mpr hx'
  have hY : 0 ≤ 1-Y := sub_nonneg.mpr hy'
  have h : core ((0+X)/8) (1+3*(0+Y)/2) =
      (5/16 : ℝ) * 1 * X^0 * (1-X)^3 * Y^0 * (1-Y)^4 +
      (5/16 : ℝ) * 4 * X^0 * (1-X)^3 * Y^1 * (1-Y)^3 +
      (5/16 : ℝ) * 6 * X^0 * (1-X)^3 * Y^2 * (1-Y)^2 +
      (5/16 : ℝ) * 4 * X^0 * (1-X)^3 * Y^3 * (1-Y)^1 +
      (5/16 : ℝ) * 1 * X^0 * (1-X)^3 * Y^4 * (1-Y)^0 +
      (7/32 : ℝ) * 3 * X^1 * (1-X)^2 * Y^0 * (1-Y)^4 +
      (19/128 : ℝ) * 12 * X^1 * (1-X)^2 * Y^1 * (1-Y)^3 +
      (29/256 : ℝ) * 18 * X^1 * (1-X)^2 * Y^2 * (1-Y)^2 +
      (29/256 : ℝ) * 12 * X^1 * (1-X)^2 * Y^3 * (1-Y)^1 +
      (19/128 : ℝ) * 3 * X^1 * (1-X)^2 * Y^4 * (1-Y)^0 +
      (1/6 : ℝ) * 3 * X^2 * (1-X)^1 * Y^0 * (1-Y)^4 +
      (47/768 : ℝ) * 12 * X^2 * (1-X)^1 * Y^1 * (1-Y)^3 +
      (19/384 : ℝ) * 18 * X^2 * (1-X)^1 * Y^2 * (1-Y)^2 +
      (323/3072 : ℝ) * 12 * X^2 * (1-X)^1 * Y^3 * (1-Y)^1 +
      (155/768 : ℝ) * 3 * X^2 * (1-X)^1 * Y^4 * (1-Y)^0 +
      (21/128 : ℝ) * 1 * X^3 * (1-X)^0 * Y^0 * (1-Y)^4 +
      (15/256 : ℝ) * 4 * X^3 * (1-X)^0 * Y^1 * (1-Y)^3 +
      (123/1024 : ℝ) * 6 * X^3 * (1-X)^0 * Y^2 * (1-Y)^2 +
      (525/2048 : ℝ) * 4 * X^3 * (1-X)^0 * Y^3 * (1-Y)^1 +
      (849/2048 : ℝ) * 1 * X^3 * (1-X)^0 * Y^4 * (1-Y)^0 := by unfold core; ring
  rw [h]
  positivity

private theorem patch01 (X Y : ℝ) (hx : 0 ≤ X) (hx' : X ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ 1) :
    0 ≤ core ((0+X)/8) (1+3*(1+Y)/2) := by
  have hX : 0 ≤ 1-X := sub_nonneg.mpr hx'
  have hY : 0 ≤ 1-Y := sub_nonneg.mpr hy'
  have h : core ((0+X)/8) (1+3*(1+Y)/2) =
      (5/16 : ℝ) * 1 * X^0 * (1-X)^3 * Y^0 * (1-Y)^4 +
      (5/16 : ℝ) * 4 * X^0 * (1-X)^3 * Y^1 * (1-Y)^3 +
      (5/16 : ℝ) * 6 * X^0 * (1-X)^3 * Y^2 * (1-Y)^2 +
      (5/16 : ℝ) * 4 * X^0 * (1-X)^3 * Y^3 * (1-Y)^1 +
      (5/16 : ℝ) * 1 * X^0 * (1-X)^3 * Y^4 * (1-Y)^0 +
      (19/128 : ℝ) * 3 * X^1 * (1-X)^2 * Y^0 * (1-Y)^4 +
      (47/256 : ℝ) * 12 * X^1 * (1-X)^2 * Y^1 * (1-Y)^3 +
      (65/256 : ℝ) * 18 * X^1 * (1-X)^2 * Y^2 * (1-Y)^2 +
      (23/64 : ℝ) * 12 * X^1 * (1-X)^2 * Y^3 * (1-Y)^1 +
      (1/2 : ℝ) * 3 * X^1 * (1-X)^2 * Y^4 * (1-Y)^0 +
      (155/768 : ℝ) * 3 * X^2 * (1-X)^1 * Y^0 * (1-Y)^4 +
      (917/3072 : ℝ) * 12 * X^2 * (1-X)^1 * Y^1 * (1-Y)^3 +
      (335/768 : ℝ) * 18 * X^2 * (1-X)^1 * Y^2 * (1-Y)^2 +
      (113/192 : ℝ) * 12 * X^2 * (1-X)^1 * Y^3 * (1-Y)^1 +
      (35/48 : ℝ) * 3 * X^2 * (1-X)^1 * Y^4 * (1-Y)^0 +
      (849/2048 : ℝ) * 1 * X^3 * (1-X)^0 * Y^0 * (1-Y)^4 +
      (1173/2048 : ℝ) * 4 * X^3 * (1-X)^0 * Y^1 * (1-Y)^3 +
      (771/1024 : ℝ) * 6 * X^3 * (1-X)^0 * Y^2 * (1-Y)^2 +
      (231/256 : ℝ) * 4 * X^3 * (1-X)^0 * Y^3 * (1-Y)^1 +
      (129/128 : ℝ) * 1 * X^3 * (1-X)^0 * Y^4 * (1-Y)^0 := by unfold core; ring
  rw [h]
  positivity

private theorem patch10 (X Y : ℝ) (hx : 0 ≤ X) (hx' : X ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ 1) :
    0 ≤ core ((1+X)/8) (1+3*(0+Y)/2) := by
  have hX : 0 ≤ 1-X := sub_nonneg.mpr hx'
  have hY : 0 ≤ 1-Y := sub_nonneg.mpr hy'
  have h : core ((1+X)/8) (1+3*(0+Y)/2) =
      (21/128 : ℝ) * 1 * X^0 * (1-X)^3 * Y^0 * (1-Y)^4 +
      (15/256 : ℝ) * 4 * X^0 * (1-X)^3 * Y^1 * (1-Y)^3 +
      (123/1024 : ℝ) * 6 * X^0 * (1-X)^3 * Y^2 * (1-Y)^2 +
      (525/2048 : ℝ) * 4 * X^0 * (1-X)^3 * Y^3 * (1-Y)^1 +
      (849/2048 : ℝ) * 1 * X^0 * (1-X)^3 * Y^4 * (1-Y)^0 +
      (31/192 : ℝ) * 3 * X^1 * (1-X)^2 * Y^0 * (1-Y)^4 +
      (43/768 : ℝ) * 12 * X^1 * (1-X)^2 * Y^1 * (1-Y)^3 +
      (293/1536 : ℝ) * 18 * X^1 * (1-X)^2 * Y^2 * (1-Y)^2 +
      (313/768 : ℝ) * 12 * X^1 * (1-X)^2 * Y^3 * (1-Y)^1 +
      (1927/3072 : ℝ) * 3 * X^1 * (1-X)^2 * Y^4 * (1-Y)^0 +
      (5/24 : ℝ) * 3 * X^2 * (1-X)^1 * Y^0 * (1-Y)^4 +
      (53/384 : ℝ) * 12 * X^2 * (1-X)^1 * Y^1 * (1-Y)^3 +
      (19/48 : ℝ) * 18 * X^2 * (1-X)^1 * Y^2 * (1-Y)^2 +
      (1103/1536 : ℝ) * 12 * X^2 * (1-X)^1 * Y^3 * (1-Y)^1 +
      (1535/1536 : ℝ) * 3 * X^2 * (1-X)^1 * Y^4 * (1-Y)^0 +
      (5/16 : ℝ) * 1 * X^3 * (1-X)^0 * Y^0 * (1-Y)^4 +
      (5/16 : ℝ) * 4 * X^3 * (1-X)^0 * Y^1 * (1-Y)^3 +
      (47/64 : ℝ) * 6 * X^3 * (1-X)^0 * Y^2 * (1-Y)^2 +
      (37/32 : ℝ) * 4 * X^3 * (1-X)^0 * Y^3 * (1-Y)^1 +
      (377/256 : ℝ) * 1 * X^3 * (1-X)^0 * Y^4 * (1-Y)^0 := by unfold core; ring
  rw [h]
  positivity

private theorem patch11 (X Y : ℝ) (hx : 0 ≤ X) (hx' : X ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ 1) :
    0 ≤ core ((1+X)/8) (1+3*(1+Y)/2) := by
  have hX : 0 ≤ 1-X := sub_nonneg.mpr hx'
  have hY : 0 ≤ 1-Y := sub_nonneg.mpr hy'
  have h : core ((1+X)/8) (1+3*(1+Y)/2) =
      (849/2048 : ℝ) * 1 * X^0 * (1-X)^3 * Y^0 * (1-Y)^4 +
      (1173/2048 : ℝ) * 4 * X^0 * (1-X)^3 * Y^1 * (1-Y)^3 +
      (771/1024 : ℝ) * 6 * X^0 * (1-X)^3 * Y^2 * (1-Y)^2 +
      (231/256 : ℝ) * 4 * X^0 * (1-X)^3 * Y^3 * (1-Y)^1 +
      (129/128 : ℝ) * 1 * X^0 * (1-X)^3 * Y^4 * (1-Y)^0 +
      (1927/3072 : ℝ) * 3 * X^1 * (1-X)^2 * Y^0 * (1-Y)^4 +
      (1301/1536 : ℝ) * 12 * X^1 * (1-X)^2 * Y^1 * (1-Y)^3 +
      (1643/1536 : ℝ) * 18 * X^1 * (1-X)^2 * Y^2 * (1-Y)^2 +
      (467/384 : ℝ) * 12 * X^1 * (1-X)^2 * Y^3 * (1-Y)^1 +
      (247/192 : ℝ) * 3 * X^1 * (1-X)^2 * Y^4 * (1-Y)^0 +
      (1535/1536 : ℝ) * 3 * X^2 * (1-X)^1 * Y^0 * (1-Y)^4 +
      (1967/1536 : ℝ) * 12 * X^2 * (1-X)^1 * Y^1 * (1-Y)^3 +
      (73/48 : ℝ) * 18 * X^2 * (1-X)^1 * Y^2 * (1-Y)^2 +
      (155/96 : ℝ) * 12 * X^2 * (1-X)^1 * Y^3 * (1-Y)^1 +
      (155/96 : ℝ) * 3 * X^2 * (1-X)^1 * Y^4 * (1-Y)^0 +
      (377/256 : ℝ) * 1 * X^3 * (1-X)^0 * Y^0 * (1-Y)^4 +
      (229/128 : ℝ) * 4 * X^3 * (1-X)^0 * Y^1 * (1-Y)^3 +
      (2/1 : ℝ) * 6 * X^3 * (1-X)^0 * Y^2 * (1-Y)^2 +
      (2/1 : ℝ) * 4 * X^3 * (1-X)^0 * Y^3 * (1-Y)^1 +
      (2/1 : ℝ) * 1 * X^3 * (1-X)^0 * Y^4 * (1-Y)^0 := by unfold core; ring
  rw [h]
  positivity

theorem core_nonneg {t z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hz : 1 ≤ z) (hz' : z ≤ 4) :
    0 ≤ core t z := by
  by_cases htlo : t ≤ 1/8
  · by_cases hzlo : z ≤ 5/2
    · have h := patch00 (8*t) (2*(z-1)/3) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (0+8*t)/8 = t by ring, show 1+3*(0+2*(z-1)/3)/2 = z by ring] at h
      exact h
    · have h := patch01 (8*t) (2*(z-1)/3-1) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (0+8*t)/8 = t by ring, show 1+3*(1+(2*(z-1)/3-1))/2 = z by ring] at h
      exact h
  · by_cases hzlo : z ≤ 5/2
    · have h := patch10 (8*t-1) (2*(z-1)/3) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (1+(8*t-1))/8 = t by ring, show 1+3*(0+2*(z-1)/3)/2 = z by ring] at h
      exact h
    · have h := patch11 (8*t-1) (2*(z-1)/3-1) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (1+(8*t-1))/8 = t by ring, show 1+3*(1+(2*(z-1)/3-1))/2 = z by ring] at h
      exact h

#print axioms core_nonneg

def phi (w : ℝ) : ℝ := 4*(1-w)*w^3
def line (w : ℝ) : ℝ := 1/2 - (5/16)*(1-w)
def score (w x : ℝ) : ℝ := 4*x^2*(w-x)*(x-3*(1-w))
def envelope (w : ℝ) : ℝ := phi w + (1/2)*(4*w^2-3*w)^2

theorem envelope_le_line {w : ℝ} (h : 3/4 ≤ w) (h' : w ≤ 1) :
    envelope w ≤ line w := by
  have E : line w - envelope w =
      (1-w)*(4*w-3)*(16*(w-3/4)^2+20*(w-3/4)+5)/16 := by
    unfold line envelope phi
    ring
  have h1 : 0 ≤ 1-w := by linarith
  have h2 : 0 ≤ 4*w-3 := by linarith
  have h3 : 0 ≤ w-3/4 := by linarith
  have hp : 0 ≤ (1-w)*(4*w-3)*(16*(w-3/4)^2+20*(w-3/4)+5)/16 := by positivity
  linarith

theorem phi_le_line {w : ℝ} (h : 3/4 ≤ w) (h' : w ≤ 1) : phi w ≤ line w := by
  have he : phi w ≤ envelope w := by unfold envelope; nlinarith [sq_nonneg (4*w^2-3*w)]
  exact he.trans (envelope_le_line h h')

theorem two_scores_le_line {w : ℝ} (h : 3/4 ≤ w) (h' : w ≤ 1) (x : ℝ) :
    phi w + score w x + score w (w-x) ≤ line w := by
  have he : envelope w - (phi w + score w x + score w (w-x)) =
      (1/2)*(4*w^2-3*w-4*x*(w-x))^2 := by
    unfold envelope score
    ring
  have hn : 0 ≤ (1/2:ℝ)*(4*w^2-3*w-4*x*(w-x))^2 := by positivity
  exact (by linarith : phi w + score w x + score w (w-x) ≤ envelope w).trans (envelope_le_line h h')

theorem single_score_le_line {w x : ℝ} (hw : 3/4 ≤ w) (hw' : w ≤ 1)
    (_hx : w/2 ≤ x) (hx' : x ≤ 3/4) : phi w + score w x ≤ line w := by
  by_cases hn : score w x ≤ 0
  · have hp := phi_le_line hw hw'
    linarith
  by_cases h0 : w = 3/4
  · exfalso
    apply hn
    have hu : 0 ≤ w-x := by linarith
    have hv : x-3*(1-w) ≤ 0 := by linarith
    unfold score
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
  have htpos : 0 < w-3/4 := lt_of_le_of_ne hw (Ne.symm h0) |> fun h => sub_pos.mpr h
  let t := w-3/4
  let z := (w-x)/t
  have htz : t*z = w-x := by
    dsimp [z]
    field_simp [show t ≠ 0 from ne_of_gt htpos]
  have hza : 1 ≤ z := by
    apply (le_div_iff₀ htpos).mpr
    linarith
  have hxb : 3*(1-w) < x := by
    by_contra hh
    apply hn
    have hu : 0 ≤ w-x := by linarith
    unfold score
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hzb : z ≤ 4 := by
    apply (div_le_iff₀ htpos).mpr
    linarith
  have hcore := core_nonneg htpos.le (show t ≤ 1/4 by dsimp [t]; linarith) hza hzb
  have h1 : w = 3/4+t := by dsimp [t]; ring
  have h2 : x = 3/4+t*(1-z) := by linarith [show t*(1-z) = t - t*z by ring]
  have himp : line w - (phi w + score w x) = t * core t z := by
    rw [h1,h2]
    unfold line phi score core
    ring
  have hprod : 0 ≤ t * core t z := mul_nonneg htpos.le hcore
  rw [← himp] at hprod
  exact sub_nonneg.mp hprod

#print axioms single_score_le_line

theorem score_bound {w x u : ℝ} (hw : w ≤ 1) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hu : u ≤ w/2) :
    score w x ≤ x * max 0 (4*u*(w-u)*(u-3*(1-w))) := by
  by_cases hn : x - 3*(1-w) ≤ 0
  · have hc : score w x ≤ 0 := by
      have hh : 0 ≤ w-x := by linarith
      unfold score
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    exact hc.trans (mul_nonneg hx (le_max_left _ _))
  have hcx : 0 ≤ x-3*(1-w) := le_of_lt (lt_of_not_ge hn)
  have hcu : 0 ≤ u-3*(1-w) := by linarith
  have hp : x*(w-x) ≤ u*(w-u) := by
    have hh : 0 ≤ w-u-x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hxu) hh]
  have hwx : 0 ≤ w-x := by linarith
  have hwu : 0 ≤ w-u := by linarith
  have hu0 : 0 ≤ u := hx.trans hxu
  have hm := mul_le_mul hp (show x-3*(1-w) ≤ u-3*(1-w) by linarith) hcx (by positivity)
  have hh : 4*x*(w-x)*(x-3*(1-w)) ≤ 4*u*(w-u)*(u-3*(1-w)) := by nlinarith
  have hm' := mul_le_mul_of_nonneg_left (hh.trans (le_max_right (0:ℝ) _)) hx
  unfold score
  nlinarith

theorem max_score_mul (w : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u * max 0 (4*u*(w-u)*(u-3*(1-w))) = max 0 (score w u) := by
  rw [mul_max_of_nonneg _ _ hu, mul_zero]
  congr 1
  unfold score
  ring

theorem bound_light_block {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {w u : ℝ} (hw : w ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ w/2) (ht : ∑ i ∈ s, x i = u)
    (hb : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ u) :
    (∑ i ∈ s, score w (x i)) ≤ max 0 (score w u) := by
  calc
    _ ≤ ∑ i ∈ s, x i * max 0 (4*u*(w-u)*(u-3*(1-w))) := by
      exact Finset.sum_le_sum (fun i hi => score_bound hw (hb i hi).1 (hb i hi).2 hu')
    _ = _ := by rw [← Finset.sum_mul,ht, max_score_mul w hu]


theorem all_small_scores {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {w : ℝ} (hw : 3/4 ≤ w) (hw' : w ≤ 1) (ht : ∑ i ∈ s, x i = w)
    (hb : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 3/4) :
    phi w + (∑ i ∈ s, score w (x i)) ≤ line w := by
  classical
  by_cases hall : ∀ i ∈ s, x i ≤ w/2
  · have hh : (∑ i ∈ s, score w (x i)) ≤ 2 * max 0 (score w (w/2)) := by
      calc
        _ ≤ ∑ i ∈ s, x i * max 0 (4*(w/2)*(w-(w/2))*((w/2)-3*(1-w))) :=
          Finset.sum_le_sum (fun i hi => score_bound hw' (hb i hi).1 (hall i hi) le_rfl)
        _ = w * max 0 (4*(w/2)*(w-(w/2))*((w/2)-3*(1-w))) := by rw [← Finset.sum_mul,ht]
        _ = 2 * ((w/2) * max 0 (4*(w/2)*(w-(w/2))*((w/2)-3*(1-w)))) := by ring
        _ = _ := by rw [max_score_mul w (by linarith : 0 ≤ w/2)]
    rw [max_def] at hh
    split at hh
    · have hL := two_scores_le_line hw hw' (w/2)
      rw [show w-w/2 = w/2 by ring] at hL
      linarith
    · have hL := phi_le_line hw hw'
      linarith
  · push Not at hall
    obtain ⟨i,hi,hi'⟩ := hall
    let u := w-x i
    have hu : ∑ j ∈ s.erase i, x j = u := by
      have hh := Finset.sum_erase_add _ x hi
      linarith
    have h0 : 0 ≤ u := by
      rw [← hu]
      exact Finset.sum_nonneg fun j hj => (hb j (Finset.mem_of_mem_erase hj)).1
    have hhalf : u ≤ w/2 := by dsimp [u]; linarith
    have huB := bound_light_block (s.erase i) x hw' h0 hhalf hu
      (fun j hj => ⟨(hb j (Finset.mem_of_mem_erase hj)).1, by
        rw [← hu]
        exact Finset.single_le_sum (fun k hk => (hb k (Finset.mem_of_mem_erase hk)).1) hj⟩)
    have hsum := Finset.sum_erase_add _ (fun j => score w (x j)) hi
    rw [max_def] at huB
    split at huB
    · have hL : phi w + score w (x i) + score w u ≤ line w :=
        two_scores_le_line hw hw' (x i)
      linarith
    · have hL := single_score_le_line hw hw' hi'.le (hb i hi).2
      linarith

#print axioms all_small_scores

def powerSum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ s, (x i)^k

def nodeTerm {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (powerSum s x 1 ^ 3 - 3 * powerSum s x 1 * powerSum s x 2 + 2 * powerSum s x 3)/6

theorem nodeReward_identity {ι : Type*} (s : Finset ι) (x : ι → ℝ) {w : ℝ}
    (ht : ∑ i ∈ s, x i = w) :
    (∑ i ∈ s, phi (x i)) + 24*(1-w)*nodeTerm s x =
      phi w + ∑ i ∈ s, score w (x i) := by
  calc
    _ = (∑ i ∈ s, (phi (x i) - score w (x i))) + (∑ i ∈ s, score w (x i))
          + 24*(1-w)*nodeTerm s x := by rw [Finset.sum_sub_distrib]; ring
    _ = _ := by
      have hh (i : ι) : phi (x i) - score w (x i) =
          12*(1-w)*w*(x i)^2 - 8*(1-w)*(x i)^3 := by unfold phi score; ring
      simp_rw [hh,Finset.sum_sub_distrib,← Finset.mul_sum]
      unfold nodeTerm powerSum
      simp only [pow_one,ht]
      unfold phi
      ring

theorem small_node_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ) {w : ℝ}
    (hw : 3/4 ≤ w) (hw' : w ≤ 1) (ht : ∑ i ∈ s, x i = w)
    (hb : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 3/4) :
    (∑ i ∈ s, phi (x i)) + 24*(1-w)*nodeTerm s x ≤ line w := by
  rw [nodeReward_identity s x ht]
  exact all_small_scores s x hw hw' ht hb

theorem heavy_numeric {w v : ℝ} (hw : w ≤ 1) (_hw0 : 0 ≤ w) (hv : 3/4 ≤ v) (hvw : v ≤ w) :
    line v + 4*(w-v)^3 + 12*(1-w)*w*(w-v)^2 ≤ line w := by
  let S := w-v
  have hS0 : 0 ≤ S := sub_nonneg.mpr hvw
  have hS1 : S ≤ 1/4 := by dsimp [S]; linarith
  have h1 : (1-w)*w ≤ 1/4-S := by
    have hh := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hw)
    dsimp [S]
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 12*S^2 by positivity)
  have hc : 3*S-8*S^2 ≤ 9/32 := by nlinarith [sq_nonneg (S-3/16)]
  have hh := mul_le_mul_of_nonneg_left hc hS0
  have hl : line w - line v = (5/16)*S := by unfold line S; ring
  change line v + 4*S^3 + 12*(1-w)*w*S^2 ≤ line w
  nlinarith

#print axioms small_node_bound
#print axioms heavy_numeric

theorem heavy_node_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) {i : ι} (hi : i ∈ s)
    {w : ℝ} (hw : w ≤ 1) (ht : ∑ j ∈ s, x j = w) (hV : 3/4 ≤ x i)
    (hx : ∀ j ∈ s, 0 ≤ x j) :
    line (x i) + (∑ j ∈ s.erase i, phi (x j)) + 24*(1-w)*nodeTerm s x ≤ line w := by
  classical
  let v := x i
  let S := w-v
  let o := s.erase i
  have hS : ∑ j ∈ o, x j = S := by
    have hh := Finset.sum_erase_add _ x hi
    dsimp [o,S,v]
    linarith
  have hS0 : 0 ≤ S := by
    rw [← hS]
    exact Finset.sum_nonneg fun j hj => hx j (Finset.mem_of_mem_erase hj)
  have hv : 0 ≤ v := hx i hi
  have hw0 : 0 ≤ w := by dsimp [S] at hS0; linarith
  have hle (j) (hj : j ∈ o) : x j ≤ S := by
    rw [← hS]
    exact Finset.single_le_sum (fun k hk => hx k (Finset.mem_of_mem_erase hk)) hj
  let M := powerSum o x 2
  let N := powerSum o x 3
  have hM : 0 ≤ M := by
    unfold M powerSum
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hN : N ≤ S*M := by
    unfold N M powerSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    nlinarith [mul_le_mul_of_nonneg_right (hle j hj) (sq_nonneg (x j))]
  have e3Id : nodeTerm s x = v*(S^2-M)/2 + (S^3-3*S*M+2*N)/6 := by
    have hm := Finset.sum_erase_add _ (fun j => (x j)^2) hi
    have hn := Finset.sum_erase_add _ (fun j => (x j)^3) hi
    have h2 : powerSum s x 2 = M + v^2 := hm.symm
    have h3 : powerSum s x 3 = N + v^3 := hn.symm
    have h1 : powerSum s x 1 = S+v := by simp [powerSum,ht,S]
    rw [nodeTerm,h1,h2,h3]
    ring
  have he3 : nodeTerm s x ≤ w*S^2/2 := by
    rw [e3Id]
    have hw' : w = S+v := by dsimp [S]; ring
    rw [hw']
    nlinarith [mul_nonneg hv hM, mul_nonneg hS0 hM, mul_nonneg hS0 (sq_nonneg S)]
  have hs3 : (∑ j ∈ o, phi (x j)) ≤ 4*S^3 := by
    calc
      _ ≤ ∑ j ∈ o, (4*S^2)*x j := by
        apply Finset.sum_le_sum
        intro j hj
        have h0 := hx j (Finset.mem_of_mem_erase hj)
        have h2 : (x j)^2 ≤ S^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hle j hj)) (add_nonneg hS0 h0)]
        have hh := mul_le_mul_of_nonneg_right h2 h0
        unfold phi
        nlinarith [pow_nonneg h0 4]
      _ = _ := by rw [← Finset.mul_sum,hS]; ring
  have hT := mul_le_mul_of_nonneg_left he3 (show 0 ≤ 24*(1-w) by linarith)
  have hlast := heavy_numeric hw hw0 hV (show x i ≤ w by dsimp [S,v] at hS0; linarith)
  change line v + 4*S^3 + 12*(1-w)*w*S^2 ≤ line w at hlast
  change line v + (∑ j ∈ o, phi (x j)) + 24*(1-w)*nodeTerm s x ≤ line w
  linarith

#print axioms heavy_node_bound

def budget (w : ℝ) : ℝ := if w ≤ 3/4 then phi w else line w

theorem node_budget {ι : Type*} (s : Finset ι) (x : ι → ℝ) {w : ℝ}
    (hw : 3/4 ≤ w) (hw' : w ≤ 1) (ht : ∑ i ∈ s, x i = w)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, budget (x i)) + 24*(1-w)*nodeTerm s x ≤ line w := by
  classical
  by_cases hall : ∀ i ∈ s, x i ≤ 3/4
  · have hb : (∑ i ∈ s, budget (x i)) = ∑ i ∈ s, phi (x i) := by
      exact Finset.sum_congr rfl fun i hi => by simp [budget,hall i hi]
    rw [hb]
    exact small_node_bound s x hw hw' ht (fun i hi => ⟨hx i hi,hall i hi⟩)
  · push Not at hall
    obtain ⟨i,hi,hV⟩ := hall
    have hu : ∑ j ∈ s.erase i, x j = w-x i := by
      have hh := Finset.sum_erase_add _ x hi
      linarith
    have hxlt (j : ι) (hj : j ∈ s.erase i) : x j ≤ 3/4 := by
      have hh : x j ≤ ∑ j ∈ s.erase i, x j :=
        Finset.single_le_sum (fun k hk => hx k (Finset.mem_of_mem_erase hk)) hj
      linarith
    have heq : (∑ j ∈ s.erase i, budget (x j)) = ∑ j ∈ s.erase i, phi (x j) := by
      exact Finset.sum_congr rfl fun j hj => by simp [budget,hxlt j hj]
    rw [← Finset.sum_erase_add _ (fun j => budget (x j)) hi, heq,
      show budget (x i) = line (x i) by simp [budget,not_le.mpr hV]]
    have hn := heavy_node_bound s x hi hw' ht hV.le hx
    linarith

#print axioms node_budget

def threeAt {ι : Type*} (s : Finset ι) (p v : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (p i)^3*v i) + 6*nodeTerm s p

def fourAt {ι : Type*} (s : Finset ι) (p v q : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (p i)^4*q i) + 4*(∑ i ∈ s, (1-p i)*(p i)^3*v i)

def potential (w v q : ℝ) : ℝ := w^4*q + phi w*v

theorem three_le_one {ι : Type*} (s : Finset ι) (p v : ι → ℝ)
    (ht : ∑ i ∈ s, p i = 1) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hv : ∀ i ∈ s, v i ≤ 1) :
    threeAt s p v ≤ 1 := by
  have hh : (∑ i ∈ s, (p i)^3*v i) ≤ (∑ i ∈ s, (p i)^3) :=
    Finset.sum_le_sum fun i hi => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv i hi) (pow_nonneg (hp i hi).1 3)
  have hh' : (∑ i ∈ s, (p i)^3) ≤ ∑ i ∈ s, (p i)^2 :=
    Finset.sum_le_sum fun i hi => by
      nlinarith [mul_nonneg (sq_nonneg (p i)) (sub_nonneg.mpr (hp i hi).2)]
  unfold threeAt nodeTerm powerSum
  simp only [pow_one,ht]
  linarith

theorem first_invariant {ι : Type*} (s : Finset ι) (p v q : ι → ℝ)
    (ht : ∑ i ∈ s, p i = 1) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hv : ∀ i ∈ s, v i ≤ 1) (hq : ∀ i ∈ s, q i ≤ 4/3*(1-v i)) :
    fourAt s p v q ≤ 4/3 * (1-threeAt s p v) := by
  have hleft : (∑ i ∈ s, (p i)^4*q i) ≤ ∑ i ∈ s, (4/3)*((p i)^3*(1-v i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hg := mul_le_mul_of_nonneg_left (hq i hi) (pow_nonneg (hp i hi).1 4)
    have hg' := mul_le_mul_of_nonneg_left (hp i hi).2 (pow_nonneg (hp i hi).1 3)
    have hg'' := mul_le_mul_of_nonneg_right hg' (show 0 ≤ 1-v i by linarith [hv i hi])
    nlinarith
  have hright : (∑ i ∈ s, (1-p i)*(p i)^3*v i) ≤ ∑ i ∈ s, (p i)^2*(1-p i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 : 0 ≤ 1-p i := by linarith [(hp i hi).2]
    have h2 := mul_le_mul_of_nonneg_left (hv i hi)
      (mul_nonneg h1 (pow_nonneg (hp i hi).1 3))
    have hg := mul_le_mul_of_nonneg_left (hp i hi).2 (sq_nonneg (p i))
    have hg' := mul_le_mul_of_nonneg_right hg h1
    nlinarith
  have e1 : (∑ i ∈ s, (p i)^3*(1-v i)) =
      (∑ i ∈ s, (p i)^3) - (∑ i ∈ s, (p i)^3*v i) := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  have e2 : (∑ i ∈ s, (p i)^2*(1-p i)) =
      (∑ i ∈ s, (p i)^2) - (∑ i ∈ s, (p i)^3) := by
    simp_rw [mul_sub,mul_one,← pow_succ,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,e1] at hleft
  rw [e2] at hright
  unfold fourAt threeAt nodeTerm powerSum
  simp only [pow_one,ht]
  linarith

theorem small_potential {w v q : ℝ} (hw : 0 ≤ w) (hcut : w ≤ 3/4)
    (hv : v ≤ 1) (hq : q ≤ 4/3*(1-v)) : potential w v q ≤ phi w := by
  have hq' := mul_le_mul_of_nonneg_left hq (pow_nonneg hw 4)
  have hd : (4/3:ℝ)*w^4 ≤ phi w := by
    have ha := mul_nonneg (pow_nonneg hw 3) (show 0 ≤ 3-4*w by linarith)
    unfold phi
    nlinarith
  have he := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hv)
  unfold potential
  nlinarith

#print axioms first_invariant
#print axioms small_potential

theorem nodeTerm_scale {ι : Type*} (s : Finset ι) (p : ι → ℝ) (w : ℝ) :
    nodeTerm s (fun i => w*p i) = w^3*nodeTerm s p := by
  have hh (k : ℕ) : powerSum s (fun i => w*p i) k = w^k*powerSum s p k := by
    unfold powerSum
    simp_rw [mul_pow,← Finset.mul_sum]
  simp only [nodeTerm, hh]
  ring

theorem potential_node {ι : Type*} (s : Finset ι) (p v q : ι → ℝ) (w : ℝ) :
    potential w (threeAt s p v) (fourAt s p v q) =
      (∑ i ∈ s, potential (w*p i) (v i) (q i)) + 24*(1-w)*nodeTerm s (fun i => w*p i) := by
  have hA : w^4 * (∑ i ∈ s, (p i)^4*q i) = ∑ i ∈ s, (w*p i)^4*q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hB : w^4*(4*(∑ i ∈ s, (1-p i)*(p i)^3*v i)) +
      phi w*(∑ i ∈ s, (p i)^3*v i) = ∑ i ∈ s, phi (w*p i)*v i := by
    rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold phi
    ring
  unfold potential threeAt fourAt
  rw [nodeTerm_scale, mul_add, mul_add, Finset.sum_add_distrib, hA, ← hB]
  unfold phi
  ring

#print axioms potential_node

inductive MassTree : Type
  | leaf
  | node (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
      (child : Fin n → MassTree)

def MassTree.v : MassTree → ℝ
  | .leaf => 0
  | .node _ p _ _ c => threeAt Finset.univ p (fun i => (c i).v)

def MassTree.q : MassTree → ℝ
  | .leaf => 0
  | .node _ p _ _ c => fourAt Finset.univ p (fun i => (c i).v) (fun i => (c i).q)

theorem MassTree.p_bound {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (i : Fin n) : p i ≤ 1 := by
  rw [← ht]
  exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ _)

theorem MassTree.invariants (T : MassTree) : T.v ≤ 1 ∧ T.q ≤ 4/3*(1-T.v) := by
  induction T with
  | leaf => norm_num [MassTree.v,MassTree.q]
  | node n p hp ht c ih =>
    have hh : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p i ∧ p i ≤ 1 :=
      fun i _ => ⟨hp i,p_bound hp ht i⟩
    exact ⟨three_le_one _ _ _ ht hh (fun i _ => (ih i).1),
      first_invariant _ _ _ _ ht hh (fun i _ => (ih i).1) (fun i _ => (ih i).2)⟩

theorem MassTree.upper (T : MassTree) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    potential w T.v T.q ≤ budget w := by
  induction T generalizing w with
  | leaf =>
    simp only [MassTree.v,MassTree.q,potential,mul_zero,add_zero]
    by_cases h : w ≤ 3/4
    · have h1 : 0 ≤ 1-w := by linarith
      simp only [budget,h,ite_true]
      unfold phi
      positivity
    · have h1 : 0 ≤ w := hw
      simp only [budget,h,ite_false,line]
      linarith
  | node n p hp ht c ih =>
    by_cases hc : w ≤ 3/4
    · rw [show budget w = phi w by simp [budget,hc]]
      exact small_potential hw hc (MassTree.invariants (.node n p hp ht c)).1
        (MassTree.invariants (.node n p hp ht c)).2
    · rw [show budget w = line w by simp [budget,hc]]
      simp only [MassTree.v,MassTree.q]
      rw [potential_node]
      have hsum : ∑ i, w*p i = w := by rw [← Finset.mul_sum, ht,mul_one]
      calc
        _ ≤ (∑ i, budget (w*p i)) + 24*(1-w)*nodeTerm Finset.univ (fun i => w*p i) := by
          apply add_le_add_left
          apply Finset.sum_le_sum
          intro i _
          exact ih i _ (mul_nonneg hw (hp i))
            (by simpa only [mul_one] using mul_le_mul hw' (MassTree.p_bound hp ht i) (hp i) zero_le_one)
        _ ≤ line w := node_budget _ _ (le_of_not_ge hc) hw' hsum (fun i _ => mul_nonneg hw (hp i))

/-- The probability-recursion upper bound for every mass-weighted finite tree. -/
theorem MassTree.q_le_half (T : MassTree) : T.q ≤ 1/2 := by
  have hh := T.upper 1 zero_le_one le_rfl
  norm_num [potential,phi,budget,line] at hh
  exact hh

#print axioms MassTree.q_le_half

def star (n : ℕ) (hn : 0 < n) : MassTree :=
  .node n (fun _ => 1/(n:ℝ)) (fun _ => by positivity) (by
    simp [Fintype.card_fin,nsmul_eq_mul,ne_of_gt hn]) (fun _ => .leaf)

theorem star_vals (n : ℕ) (hn : 0 < n) :
    (star n hn).v = 1 - 3/(n:ℝ) + 2/(n:ℝ)^2 ∧ (star n hn).q = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  constructor
  · simp [star,MassTree.v,threeAt,nodeTerm,powerSum,nsmul_eq_mul]
    field_simp
  · simp [star,MassTree.q,MassTree.v,fourAt]

def twoStars (n : ℕ) (hn : 0 < n) : MassTree :=
  .node 2 (fun _ => 1/2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_succ])
    (fun _ => star n hn)

theorem twoStars_q (n : ℕ) (hn : 0 < n) :
    (twoStars n hn).q = (1 - 3/(n:ℝ) + 2/(n:ℝ)^2)/2 := by
  simp [twoStars,MassTree.q,fourAt,star_vals]
  ring

/-- Sharpness in the recursive mass model, using equally weighted leaves. -/
theorem witnesses_arbitrarily_close (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 0 < n), 1/2-ε < (twoStars n hn).q := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3/(2*ε))
  have hn' : 0 < n := by
    have hh : (0:ℝ) < 3/(2*ε) := by positivity
    exact_mod_cast hh.trans hn
  refine ⟨n,hn',?_⟩
  rw [twoStars_q]
  have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hf : 3/(n:ℝ) < 2*ε := by
    apply (div_lt_iff₀ hn'').mpr
    have he := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hn
    linarith
  have hpos : (0:ℝ) ≤ 2/(n:ℝ)^2 := by positivity
  linarith

#print axioms witnesses_arbitrarily_close

/-- The probability of four distinct uniform draws from n labels. -/
def distinctFraction (n : ℕ) : ℝ :=
  (1-1/(n:ℝ))*(1-2/(n:ℝ))*(1-3/(n:ℝ))

theorem distinctFraction_bound (n : ℕ) (hn : 4 ≤ n) :
    1-6/(n:ℝ) ≤ distinctFraction n := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let a := 1/(n:ℝ)
  let b := 2/(n:ℝ)
  let c := 3/(n:ℝ)
  have hc : 0 ≤ 1-c := by
    dsimp [c]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    linarith
  have hab : 0 ≤ a*b := by dsimp [a,b]; positivity
  have h1 := mul_nonneg hab hc
  have h2 : 0 ≤ c*(a+b) := by dsimp [a,b,c]; positivity
  have he : a+b+c = 6/(n:ℝ) := by dsimp [a,b,c]; ring
  change 1-6/(n:ℝ) ≤ (1-a)*(1-b)*(1-c)
  nlinarith

/-- Uniform asymptotic upper bound once the density with replacement is
    identified with a mass-tree value. -/
theorem density_upper_with_correction (T : MassTree) {n : ℕ} (hn : 4 ≤ n)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : d*distinctFraction n = T.q) :
    d ≤ 1/2+6/(n:ℝ) := by
  have hh := mul_le_mul_of_nonneg_left (distinctFraction_bound n hn) hd0
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ (6:ℝ)/(n:ℝ) by positivity)
  have hb := T.q_le_half
  rw [← h] at hb
  nlinarith

#print axioms density_upper_with_correction

theorem recursive_model_exact : IsLUB (Set.range MassTree.q) (1/2:ℝ) := by
  constructor
  · rintro x ⟨T,rfl⟩
    exact T.q_le_half
  · intro r hr
    by_contra! h
    obtain ⟨n,hn,hh⟩ := witnesses_arbitrarily_close (1/2-r) (by linarith)
    have hupper := hr (show (twoStars n hn).q ∈ Set.range MassTree.q from ⟨_,rfl⟩)
    linarith

#print axioms recursive_model_exact
end
end KiwiLean.Wave4_3
