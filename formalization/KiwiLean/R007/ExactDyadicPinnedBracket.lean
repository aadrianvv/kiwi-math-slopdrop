import KiwiLean.R007.ExactQuarterMovedSplit
import KiwiLean.R007.ExactCofinalMeshResidual
import KiwiLean.R007.ExactCofinalMovingCash

/-! A two-sided approximation along arbitrary moving realized records.
The mesh level may be increased after fixing the uniform mesh tolerance,
so the same bracket can use a dyadic mesh chosen for the limiting kernel. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology

variable {size : ℕ → ℕ}

def fullCash (S : SharedIncoming (1/4) size) (k : ℕ) : ℝ :=
  completeLatePrice (w := S.w k) (v := S.v k) (size k) (S.lp k) (S.x k) (S.y k)

theorem dyadic_pinned_bracket (S : SharedIncoming (1/4) size) (sc : Tendsto size atTop atTop)
    (cut : ∀ k, S.L k = quarterSide (temperature (size k))) {r ε : ℝ} (rp : 0 < r)
    (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ k in atTop,
      movingMeshCash S (2 ^ m) k r ≤ fullCash S k + ε/4 ∧
      fullCash S k ≤ movingMeshCash S (2 ^ m) k (-r) + ε/4 := by
  let M := fun k => temperature (size k)
  have mp (k) : 0 < M k := temperature_pos _
  have lt0 : Tendsto M atTop atTop := temperature_large.comp sc
  let d := fun k => S.L k + S.w k
  let e := fun k => S.L k + S.v k
  let u := fun k => sideOffset (originalTilt (size k)) (S.L k) (S.w k) (S.v k) / sqrt (M k)
  have dc := macroscopic_side_of_loc M mp lt0 d S.sx
  have ec := macroscopic_side_of_loc M mp lt0 e S.sy
  have U : Tendsto u atTop (𝓝 (2 * (S.u - S.z))) :=
    unequal_side_count_drift M mp lt0 d e S.sx S.sy
  have bl : 1/2 < b := by unfold b; linarith only [log_two_gt_d9]
  have br : b < 1 := by unfold b; linarith only [log_two_lt_d9]
  obtain ⟨γ, G, gp, fine, bill, win⟩ :=
    cofinal_mesh_window (B := fineQuarterError r) ep bl br M _ mp lt0 d e dc ec (U.div_const r)
  have large : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [large.eventually_ge_atTop G] with m gm
  have gp' : 0 < 2 ^ m := gp.trans_le gm
  have fine' : (b - 1/4) / ((2 ^ m : ℕ) : ℝ) ≤ γ :=
    (div_le_div_of_nonneg_left (by linarith only [bl]) (Nat.cast_pos.mpr gp)
      (Nat.cast_le.mpr gm)).trans fine
  filter_upwards [win] with k win
  obtain ⟨big, gg, wd, we, near, hu⟩ := win
  change 3 * γ * |u k / r| ≤ 3/4 at hu
  rw [abs_div, abs_of_pos rp, ← mul_div_assoc, div_le_iff₀ rp] at hu
  have drift : 3 * γ * |u k| ≤ 3 * r / 4 := by linarith only [hu]
  obtain ⟨left, right⟩ := quarter_fine_arbitrary_split rp big gg _ gp' fine' _ _ _ (size k)
    (cut k) wd.1 wd.2 we.1 we.2 near (S.lp k) (S.x k) (S.y k) drift
  exact ⟨left.trans (add_le_add le_rfl bill), right.trans (add_le_add le_rfl bill)⟩

#print axioms dyadic_pinned_bracket
end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
