import KiwiLean.R398.PeelVertex

/-!
# A single choice of power for all early chart errors

If every local input uses a common upper bound A m^(-β), set
ε = R^(-β/120). Before the time cut plus its overshoot allowance,
m ≥ R^(1/3), and the input errors are little-oh of the cube of the
block mesh. This leaves room for the absolute anchor constants.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Scale (ε R A β L : ℝ) : Prop where
  fine : Fine ε 1
  top : √ε ≤ 1/100
  allows : ∀ m : ℝ, 0 < m → log R - log m ≤ log R/2 + 1/2 →
    L ≤ m ∧ Small (A*m^(-β)) (mesh ε/100)

theorem scale_eventually {A β : ℝ} (ap : 0 < A) (bp : 0 < β) (L : ℝ) :
    ∀ᶠ R : ℝ in atTop, Scale (R^(-(β/120))) R A β L := by
  have qp : 0 < β/120 := by positivity
  filter_upwards [fine_eventually qp zero_le_one,
    (tendsto_rpow_neg_atTop qp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/100)^2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually (eventually_ge_atTop L),
    (tendsto_rpow_atTop (by positivity : 0 < β/12)).eventually
      (eventually_ge_atTop (64000000*A)),eventually_ge_atTop (exp 3)] with R fine top large big high
  have rp : 0 < R := (exp_pos _).trans_le high
  have lg : 3 ≤ log R := by simpa only [log_exp] using log_le_log (exp_pos _) high
  refine ⟨fine,sqrt_le_iff.mpr ⟨by norm_num,top.le⟩,?_⟩
  intro m mp early
  have cmp : R^((1:ℝ)/3) ≤ m := by
    rw [← log_le_log_iff (by positivity) mp,log_rpow rp]
    linarith only [early,lg]
  refine ⟨large.trans cmp,⟨div_pos (mesh_pos fine.pos) (by norm_num),
    by linarith only [fine.tiny],?_⟩⟩
  have low := rpow_le_rpow_of_nonpos (by positivity) cmp (neg_nonpos.mpr bp.le)
  rw [← rpow_mul rp.le] at low
  have hi := mul_le_mul_of_nonneg_right big
    (by positivity : 0 ≤ R^(((1:ℝ)/3)*(-β)))
  rw [← rpow_add rp] at hi
  rw [mesh,div_pow,← rpow_mul_natCast rp.le,← rpow_mul_natCast rp.le,
    show -(β/120)*((10:ℕ):ℝ)*((3:ℕ):ℝ) = β/12 + (1/3)*(-β) by norm_num;ring]
  linarith only [hi,mul_le_mul_of_nonneg_left low ap.le]

theorem Scale.early {ε U A β L : ℝ} {X : Frame} {D : Set Site} (S : Scale ε U A β L)
    (eq : U = radius D) (sound : X.Sound D)
    (early : X.state.clock ≤ log (radius D)/2 + 1/2) :
    L ≤ radius X.sites ∧ Small (A*(radius X.sites)^(-β)) (mesh ε/100) := by
  apply S.allows _ sound.pos
  rwa [eq,← sound.clock]

theorem cubic {ε r : ℝ} (tiny : Small r (mesh ε/100)) : 2*r ≤ mesh ε ^ 3 := by
  have hp : 0 < mesh ε := by linarith only [tiny.pos]
  linarith only [tiny.bound,show 0 < mesh ε^3 by positivity]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
