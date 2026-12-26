import KiwiLean.S0003.StarDirectionCore
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! An actual globally smooth compactly supported Euclidean obstacle test for
an arbitrary smooth angular radius. It is constant near the pole and includes
the obstacle exactly. Its support is explicit, rather than supplied by an
abstract Sobolev approximation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Metric Filter
open scoped ContDiff Topology Classical
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def starTargetRaw (R:H→ℝ) (β:ℕ) (x:H):ℝ:=(R (starDirection x)/‖x‖)^β

def starTrial (R:H→ℝ) (β:ℕ) (χ:ℝ→ℝ) (a:ℝ) (x:H):ℝ:=
  if x=0 then 1 else χ ((starTargetRaw R β x-a)/(1-a))

theorem starTrial_one {R:H→ℝ} {β:ℕ} {χ:ℝ→ℝ} {a:ℝ} (a1:a<1)
    (right:∀t,1≤t→χ t=1) {x:H} (cover:x=0 ∨ ‖x‖≤R (starDirection x)):
    starTrial R β χ a x=1:=by
  by_cases hx:x=0
  · simp [starTrial,hx]
  rw [starTrial,ite_eq_right hx]
  apply right
  apply (one_le_div (sub_pos.mpr a1)).2
  have b:1≤R (starDirection x)/‖x‖:=(one_le_div (norm_pos_iff.mpr hx)).mpr (cover.resolve_left hx)
  have :=one_le_pow₀ b (n:=β)
  dsimp only [starTargetRaw]
  linarith

theorem starTrial_contDiff {R:H→ℝ} {β:ℕ} {χ:ℝ→ℝ} {a l:ℝ} (a1:a<1) (lp:0<l)
    (rs:ContDiff ℝ ∞ R) (cs:ContDiff ℝ ∞ χ)
    (lower:∀e:H,‖e‖=1→l≤R e) (right:∀t,1≤t→χ t=1):ContDiff ℝ ∞ (starTrial R β χ a):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:H) lp] with y hy
    apply starTrial_one a1 right
    by_cases yz:y=0
    · exact Or.inl yz
    · exact Or.inr ((show ‖y‖<l by simpa only [Metric.mem_ball,dist_zero_right] using hy).le.trans
        (lower _ (star_direction_norm yz)))
  · have nz:=norm_ne_zero_iff.mpr hx
    have rd:ContDiffAt ℝ ∞ (starTargetRaw R β) x:=
      ((rs.contDiffAt.comp x (star_direction_contDiffAt hx)).div (contDiffAt_norm ℝ hx) nz).pow β
    have sm:ContDiffAt ℝ ∞ (fun y=>χ ((starTargetRaw R β y-a)/(1-a))) x:=
      cs.contDiffAt.comp x ((rd.sub contDiffAt_const).div_const _)
    apply sm.congr_of_eventuallyEq
    filter_upwards [compl_singleton_mem_nhds hx] with y hy
    exact ite_eq_right hy

theorem starTrial_zero_of_outer {R:H→ℝ} {β:ℕ} (bp:0<β) {χ:ℝ→ℝ} {a A:ℝ}
    (ap:0<a) (a1:a<1) (apr:0<A) (right:∀t,t≤0→χ t=0)
    (range:∀e:H,‖e‖=1→0≤R e ∧ R e≤A) {x:H} (outside:A/a≤‖x‖) :
    starTrial R β χ a x=0:=by
  have xp:0<‖x‖:=(div_pos apr ap).trans_le outside
  have nz:=norm_pos_iff.mp xp
  rw [starTrial,ite_eq_right nz]
  apply right
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_pos.mpr a1).le
  apply sub_nonpos.mpr
  rcases range _ (star_direction_norm nz) with ⟨rl,ru⟩
  have b:R (starDirection x)/‖x‖≤a:=(div_le_iff₀ xp).mpr (ru.trans (by
    simpa only [mul_comm] using ((div_le_iff₀ ap).mp outside)))
  have low:0≤R (starDirection x)/‖x‖:=div_nonneg rl xp.le
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
  change (R (starDirection x)/‖x‖)^(m+1)≤a
  rw [pow_succ]
  exact (mul_le_of_le_one_left low (pow_le_one₀ low (b.trans a1.le))).trans b

theorem starTrial_compact [FiniteDimensional ℝ H] {R:H→ℝ} {β:ℕ} (bp:0<β)
    {χ:ℝ→ℝ} {a A:ℝ} (ap:0<a) (a1:a<1) (apr:0<A) (left:∀t,t≤0→χ t=0)
    (range:∀e:H,‖e‖=1→0≤R e ∧ R e≤A) :
    HasCompactSupport (starTrial R β χ a):=by
  apply HasCompactSupport.intro (isCompact_closedBall (0:H) (A/a))
  intro x hx
  apply starTrial_zero_of_outer bp ap a1 apr left range
  by_contra! h
  exact hx (show x∈closedBall (0:H) (A/a) by simpa only [Metric.mem_closedBall,dist_zero_right] using h.le)

#print axioms starTrial_contDiff
#print axioms starTrial_compact
end KiwiLean.S0003
