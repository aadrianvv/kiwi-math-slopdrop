import KiwiLean.R404.DriveMoments
import KiwiLean.R404.DriveBound

/-! One modulus controls the signed first two moments and
the rate at which the conformal clock is consumed, on every
possible domain encountered by a plan. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical

structure Control (L A C ε : ℝ) : Prop where
  lp : 0 ≤ L
  cp : 0 ≤ C
  pos : 0 < mesh ε
  small : mesh ε ≤ 1
  tiny : cap L*mesh ε ≤ 1
  every : ∀ {ι : Type} {X : ι → Frame} {i : ι} {K : ℝ} (r : Round X i ε K A),
    |∫ ω, r.tip ω ∂μ| ≤ C * mesh ε ^ 3 ∧
    |(∫ ω, (r.tip ω)^2 ∂μ) - 6*(∫ ω, step r ω ∂μ)| ≤ C * mesh ε ^ 3 ∧
    1/8 * mesh ε ^ 2 ≤ ∫ ω, step r ω ∂μ

theorem uniform_control {L A : ℝ} (lp : 0 ≤ L) (ap : 0 ≤ A) :
    ∃ C t : ℝ, 0 < t ∧ ∀ ε : ℝ, 0 < ε → mesh ε ≤ t → Control L A C ε := by
  obtain ⟨s,J,reg⟩ := exists_uniform regular_mem ap
  obtain ⟨t,H,sk⟩ := exists_uniform skew_mem ap
  let C := measuredK A J H
  have cp : 0 ≤ C := ap.trans (measured_ge ap reg.error sk.error)
  have f : 0 < C+cap L+1 := by unfold cap;positivity
  refine ⟨C,min 1 (min (min s t) ((1/100)/(C+cap L+1))),
    lt_min one_pos (lt_min (lt_min reg.positive sk.positive) (by positivity)),?_⟩
  intro ε ep le
  have pos := mesh_pos ep
  obtain ⟨sm,h⟩ := le_min_iff.mp le
  obtain ⟨good,small⟩ := le_min_iff.mp h
  have low := (le_div_iff₀ f).mp small
  have p := mul_nonneg cp pos.le
  have q := mul_nonneg (show 0 ≤ cap L by unfold cap;positivity) pos.le
  have tiny : C*mesh ε ≤ 1/100 := by linarith
  refine ⟨lp,cp,pos,sm,by linarith,?_⟩
  intro ι X i K r
  have drv := solve_tip r ep ap reg sk good
  have b := drv.clock_lower (test r) tiny
  simpa only [C,block,Block.total,Block.mass,Block.time,Block.mean,step,Function.comp_apply,
    Measure.restrict_univ,probReal_univ,mul_one] using And.intro drv.mean (And.intro drv.second b)

#print axioms uniform_control

end
end KiwiLean.R404.Triangular.Drive
