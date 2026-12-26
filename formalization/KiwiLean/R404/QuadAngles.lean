import KiwiLean.R404.QuadStable

/-! Recover the angular lifts from directions, without assuming
convergence of any angle beforehand. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

theorem real_limit {a : ℕ → ℝ} {d : ℂ}
    (dir : Tendsto (fun n => direction (a n)) atTop (𝓝 d))
    (bounds : ∀ᶠ n in atTop, 1/2 ≤ a n ∧ a n + 1/2 ≤ 2*π) :
    ∃ t : ℝ, Tendsto a atTop (𝓝 t) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨N,ok⟩ := eventually_atTop.mp (bounds.and
    (Metric.tendsto_nhds.mp dir (min ε 1/4) (by positivity)))
  refine ⟨N,?_⟩
  intro i hi j hj
  obtain ⟨⟨li,ui⟩,mi⟩ := ok i hi
  obtain ⟨⟨lj,uj⟩,mj⟩ := ok j hj
  rw [dist_comm] at mj
  obtain ⟨k,le⟩ := Boundary.lift (a i) (a j)
  have st : |a i - k*(2*π) - a j| < min ε 1 :=
    le.trans_lt (by linarith only [mi,mj,dist_triangle (direction (a i)) d (direction (a j))])
  obtain ⟨e,g⟩ := lt_min_iff.mp st
  have zero : k = 0 := by
    rw [abs_lt] at g
    rcases lt_trichotomy k 0 with l|m|r
    · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith only [g.2,li,uj,mul_le_mul_of_nonneg_right h two_pi_pos.le]
    · exact m
    have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [g.1,lj,ui,mul_le_mul_of_nonneg_right h two_pi_pos.le]
  simpa only [Real.dist_eq,zero,Int.cast_zero,zero_mul,sub_zero] using e

structure Gap (z : Triple) (c : ℝ) : Prop where
  start : c ≤ z 0
  next : z 0+c ≤ z 1
  last : z 1+c ≤ z 2
  endpt : z 2+c ≤ 2*π

theorem Gap.bounds {z : Triple} {c : ℝ} (g : Gap z c) (big : 1/2 < c) (i : Fin 3) :
    1/2 ≤ z i ∧ z i + 1/2 ≤ 2*π := by
  fin_cases i <;> constructor <;> linarith! only [g.start,g.next,g.last,g.endpt,big]

#print axioms real_limit

end
end KiwiLean.R404.Triangular.QuadLimit
