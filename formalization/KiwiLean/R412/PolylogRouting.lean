import KiwiLean.R412.PolylogWindows

/-!
# R412: the polylogarithmic cost of the anchored orders and final routes

The indexing set multiplies the tour bound, unlike the overload test
itself. Here the number of assignments per dyadic band is bounded
independently of the source graph. The three-window sum costs four
additional logarithms: one for the bands and three for the window size.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
open Perturbation
variable {X J I E : Type*} {B Z : Type} [Fintype X] [Fintype E]
  (R : Scheme X J I B Z E) {h p a : ℕ}

namespace Polylog

def jobs (h : ℕ) : ℕ := h*h*(h+1)^2
def cap (h : ℕ) : ℕ := h+3*jobs h
def bin (h : ℕ) : ℝ := 4 * (density h * load h +
  ((jobs h:ℝ) * (1+1)) * slots h * (3 * cost (cap h) 1))
def route (h : ℕ) : ℝ := h * (4*bin h + 3*(h:ℝ))

lemma test_count {n : ℕ} (hn : 2 ≤ n) (ha : a ≤ jobs h * (levels n+1)) :
    a ≤ cap h * n^1 := by
  have hh : levels n ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [pow_one]
  calc
    _ ≤ jobs h * (3*n) := ha.trans (Nat.mul_le_mul_left _ (by omega))
    _ = 3*jobs h*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma count_jobs {n : ℕ} (hn : 2 ≤ n) (ha : a ≤ jobs h * (levels n+1)) :
    Bound n a ((jobs h:ℝ) * (1+1)) 1 := by
  have hc := (Bound.level n).add ((Bound.fixed n zero_le_one).raise hn (show 0 ≤ 1 by decide))
  refine ((Bound.fixed n (Nat.cast_nonneg (jobs h))).mul hc).mono (by positivity) ?_
  exact_mod_cast ha

lemma bin_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (hx : R.auxiliary.card ≤ h)
    (hW : R.W ≤ h * levels (Fintype.card X)^p) (ha : a ≤ jobs h * (levels (Fintype.card X)+1)) :
    Bound (Fintype.card X) (R.binBudget a) (bin h * R.D) (p+28) := by
  let n := Fintype.card X
  have hv : h ≤ cap h := Nat.le_add_right _ _
  have ht := threshold_bound R hn (hb.trans hv) (hΔ.trans hv) (he.trans hv)
    (hx.trans hv) (hW.trans (Nat.mul_le_mul_right _ hv)) (test_count hn ha)
  have hexc := ((density_bound R hn hb hΔ he).mul (load_bound R hb hΔ hW)).raise
    hn (show 20+p ≤ p+28 by omega)
  have hw := (count_jobs hn ha).mul (slots_bound R hn hb hΔ)
  have hs : Bound n ((a:ℝ) * ((3*(2*R.windows+1) : ℕ):ℝ) * (3*R.threshold a))
      (((jobs h:ℝ)*(1+1))*slots h*(3*(cost (cap h) 1 * R.D))) (p+28) := by
    exact (hw.mul ((Bound.fixed n (by norm_num : (0:ℝ) ≤ 3)).mul ht)).raise hn (by omega)
  have hd := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 4)).mul (hexc.add hs)
  rw [Nat.zero_add] at hd
  unfold Scheme.binBudget bin
  convert hd using 1
  ring

lemma route_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (hx : R.auxiliary.card ≤ h)
    (hW : R.W ≤ h * levels (Fintype.card X)^p) (ha : a ≤ jobs h * (levels (Fintype.card X)+1)) :
    Bound (Fintype.card X) (R.routeBudget a) (route h * R.D) (p+28) := by
  let n := Fintype.card X
  have hk := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 4)).mul (bin_bound R hn hb hΔ he hx hW ha)
  rw [Nat.zero_add] at hk
  have ht := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 3)).mul
    ((Bound.nat n hΔ).mul (Bound.fixed n (Nat.cast_nonneg R.D)))
  have hd := (Bound.nat n hb).mul (hk.add (ht.raise hn (Nat.zero_le _)))
  rw [Nat.zero_add] at hd
  unfold Scheme.routeBudget route
  convert hd using 1
  ring

end Polylog

namespace Scheme
open Polylog

theorem routeBudget_polylog [Fintype B] (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) (ht : Fintype.card B ≤ h)
    (hx : R.auxiliary.card ≤ h) (hW : R.W ≤ h * levels (Fintype.card X)^p)
    (ha : a ≤ Fintype.card B * Fintype.card E * (Fintype.card E+1)^2 *
      (levels (Fintype.card X)+1)) :
    R.routeBudget a ≤ route h * R.D * (levels (Fintype.card X):ℝ)^(p+28) := by
  refine (route_bound R hn hb hΔ he hx hW (ha.trans ?_)).le
  unfold jobs
  gcongr

#print axioms routeBudget_polylog
end Scheme
end KiwiLean.R412.Routing
