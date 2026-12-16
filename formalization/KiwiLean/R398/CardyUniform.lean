import KiwiLean.R398.CardyPair

/-!
# Uniform expansion and separation in a single neighborhood

The admissible scale depends only on the physical approximation constant,
not on the angular layer K used in the occupation argument.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure Uniform (p : Triple) (A δ J : ℝ) : Prop where
  positive : 0 < δ
  error : 0 < J
  close : ∀ z : Triple, ∀ u : ℝ, 0 < u → u ≤ δ → ‖z-p‖ ≤ A*u^3 →
    |k z - k p| ≤ separation ∧ |a p|/2 ≤ |a z|
  expansion : ∀ z y : Triple, ∀ u w t : ℝ, 0 < u → u ≤ δ → ‖z-p‖ ≤ A*u^3 →
    |w| ≤ 2*u → t ∈ Icc (0:ℝ) (2*u^2) → Move z y w t u A →
      |Phi y - Phi z - a z * (w+k z*(w^2-6*t))| ≤ J*u^3

theorem exists_uniform {p : Triple} (h : p ∈ chart) {A : ℝ} (ap : 0 ≤ A) :
    ∃ δ J, Uniform p A δ J := by
  obtain ⟨r,L,H⟩ := exists_patch h
  have lp := zero_lt_one.trans_le H.one
  have sp : 0 < spanK L A := by unfold spanK markK;positivity
  have jp : 0 < rowK L A := by unfold rowK spanK markK;positivity
  have a0 := abs_pos.mpr (a_neg h).ne
  have kcont : ContinuousAt (fun z => |k z - k p|) p :=
    ((k_smooth h).continuousAt.sub continuousAt_const).abs
  have acont : ContinuousAt (fun z => |a z|) p := (a_smooth h).continuousAt.abs
  have near : ∀ᶠ z in 𝓝 p, |k z-k p| < separation ∧ |a p|/2 < |a z| :=
    (kcont.eventually_lt continuousAt_const (by simpa using separation_pos)).and
      (continuousAt_const.eventually_lt acont (by linarith))
  obtain ⟨ρ,ρp,good⟩ := Metric.mem_nhds_iff.mp near
  let δ := min 1 (min r (ρ/2) / (spanK L A + A))
  have rp := H.positive
  have dp : 0 < δ := by unfold δ;positivity
  have small {u : ℝ} (le : u ≤ δ) : u ≤ 1 := le.trans (min_le_left _ _)
  have size {u : ℝ} (up : 0 < u) (le : u ≤ δ) :
      spanK L A*u + A*u^3 ≤ min r (ρ/2) := by
    have d := (le_div_iff₀ (by positivity : 0 < spanK L A+A)).mp (le.trans (min_le_right _ _))
    linarith only [d,mul_le_mul_of_nonneg_left (pow_le_of_le_one up.le (small le)
      (by decide : (3:ℕ) ≠ 0)) ap]
  refine ⟨δ,rowK L A,dp,jp,?_,?_⟩
  · intro z u up le close
    have b : z ∈ ball p ρ := by
      rw [mem_ball,dist_eq_norm]
      linarith only [close,(size up le).trans (min_le_right _ _),mul_pos sp up,ρp]
    exact ⟨(good b).1.le,(good b).2.le⟩
  · intro z y u w t up le close tip time move
    apply H.expansion ap up (small le) _ tip time move
    intro x hx
    rw [mem_closedBall]
    apply (dist_triangle x z p).trans
    rw [dist_eq_norm z p]
    exact (add_le_add (mem_closedBall.mp hx) close).trans ((size up le).trans (min_le_left _ _))

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
