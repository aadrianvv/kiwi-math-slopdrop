import KiwiLean.S0009.WindowEvents
import KiwiLean.S0009.PastCeiling
import KiwiLean.S0009.PastPrice
import KiwiLean.S0009.StoppedSmoothing

/-! A one-time witness at the original deterministic horizon.
The terminal parity is chosen to match the first-passage lattice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def Solid (n h : ℕ) (x l : ℝ) : Prop :=
  ∀ k ≤ n, k%2 = h%2 → ((n:ℝ)-k)*V.speed^2 ≤ 4*x →
    l ≤ (V.through h).real (duration k)

lemma residual_fits {n h : ℕ} {x y : ℝ} (heat : V.speed*√n = y)
    (small : 4*x+4 ≤ y^2) {t : Word} (g : t ∈ V.GoodKilled x (n+h)) :
    t.length ≤ n ∧ (n-t.length)%2 = h%2 ∧ ((n:ℝ)-↑(n-t.length:ℕ))*V.speed^2 ≤ 4*x := by
  have P : t.length*V.speed^2 < 4*x := lt_of_not_ge g.2.1
  have B : n*V.speed^2 = y^2 := by rw [←heat,mul_pow,sq_sqrt (by positivity),mul_comm]
  have H : t.length ≤ n := by
    exact_mod_cast le_of_mul_le_mul_right (show (t.length:ℝ)*V.speed^2 ≤ n*V.speed^2 by linarith)
      (sq_pos_of_pos V.speed_pos)
  have Q : t.length%2 = (n+h)%2 := g.1.1
  exact ⟨H,by omega,by rw [Nat.cast_sub H];linarith⟩

theorem witness_lower {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    {a b c h n : ℕ} (e : h = a+b+c) {x y : ℝ} (xp : 128 ≤ x) (yp : 0 < y)
    (heat : V.speed*√n = y)
    (lb : y^2+3 ≤ h*V.speed) (ub : h*V.speed ≤ y^2+4)
    (small : 4*x+4 ≤ y^2) (large : 4*x < b*V.speed)
    {u l v : ℝ} (lo : V.Smooth a u) (mid : V.Smooth (a+b) u) (hi : V.Smooth c u)
    (solid : V.Solid n h x l) (vp : 0 ≤ v) (res : v ≤ l-u*pastFee (h*V.speed) x) :
    V.fee h n * (v*V.experiment.real (V.GoodKilled x (n+h))) ≤ μ.real (Witness n y) := by
  apply le_trans _ (S.win_words n y)
  apply V.fair_lower vp inter_subset_left (V.GoodPast x h)
  · intro t g
    obtain ⟨H,Q,D⟩ := V.residual_fits heat small g
    exact (res.trans (sub_le_sub (solid _ (Nat.sub_le _ _) Q D) le_rfl)).trans
      (V.past_price e xp large lo mid hi)
  intro t g w h1 h2 h3
  have H := (V.residual_fits heat small g).1
  have K : (w++t).length = n := by rw [List.length_append,h3];omega
  exact ⟨K,fun path m => V.glued_witness h1 xp yp heat lb ub small h2 g m K⟩

end Tilt
end KiwiLean.S0009
