import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-! A real-valued cdf sandwich yields the exact limiting probability at
every continuity point, even when each row of the triangular array lives
on a different probability space. -/
namespace KiwiLean.S0006
open Filter
open scoped Topology

theorem cdf_limit_of_sandwich
    (p e : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hF : ContinuousAt F t) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ s, Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (t-δ) ≤ p n + e n/δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (t+δ) + e n/δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hF (ε/3) (by linarith)
  let δ := r/2
  have hd : 0<δ := by dsimp [δ]; linarith
  have hd' : δ<r := by dsimp [δ]; linarith
  have hpF := hclose (show dist (t+δ) t<r by rw [Real.dist_eq]; rw [show t+δ-t=δ by ring,abs_of_pos hd]; exact hd')
  have hmF := hclose (show dist (t-δ) t<r by rw [Real.dist_eq]; rw [show t-δ-t= -δ by ring,abs_neg,abs_of_pos hd]; exact hd')
  have hgp := Metric.tendsto_nhds.mp (hg (t+δ)) (ε/3) (by linarith)
  have hgm := Metric.tendsto_nhds.mp (hg (t-δ)) (ε/3) (by linarith)
  have he' : Tendsto (fun n => e n/δ) atTop (𝓝 0) := by
    simpa using he.div_const δ
  have herror := Metric.tendsto_nhds.mp he' (ε/3) (by linarith)
  filter_upwards [hgp,hgm,herror,hlo δ hd,hhi δ hd] with n hp hm heN hl hu
  rw [Real.dist_eq] at hpF hmF hp hm heN ⊢
  rw [sub_zero] at heN
  have hpF' := abs_lt.mp hpF
  have hmF' := abs_lt.mp hmF
  have hp' := abs_lt.mp hp
  have hm' := abs_lt.mp hm
  have heN' := abs_lt.mp heN
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms cdf_limit_of_sandwich
end KiwiLean.S0006
