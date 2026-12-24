import KiwiLean.R552.GrowingTransferFinite
import KiwiLean.R552.UniformInputs

/-!
# Passing from the finite transfer test to a single sequence of good activities

The witness tilt is chosen once at each positive defect. Only the fixed
power 64·240+1 is needed to beat the lower bound on late non-block ties.
-/

set_option autoImplicit false
open Filter
open scoped Classical Topology
noncomputable section
namespace KiwiLean.R552

theorem growingTransfer : GrowingTransfer := by
  intro q d k s G hq hd hk hks h12 hreg hTie hs
  let W (n : ℕ) (hn : 0 < s n) : BlockTransferData (q n) (d n) (k n) (s n) :=
    Classical.choice (exists_blockTransferData (hq n) (lt_of_lt_of_le (by norm_num : 0<2) (hd n)) (h12 n) (hks n) hn)
  let z (n : ℕ) : ℝ := if h : 0 < s n then (W n h).x else 1
  let t (n : ℕ) : ℝ := transferDefectBase (s n)
  have hPos : ∀ᶠ n in atTop, 0 < s n := hs.eventually (eventually_gt_atTop 0)
  have hT : Tendsto t atTop atTop := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs
    have H' : Tendsto (fun n => 1+(s n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) H
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).comp H'
  have hv : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hT
  refine ⟨z,?_,?_,?_⟩
  · filter_upwards [hPos] with n hn
    rw [show z n = (W n hn).x by exact dite_eq_left hn]
    exact (W n hn).activity_1
  · filter_upwards [hPos] with n hn
    rw [show z n = (W n hn).x by exact dite_eq_left hn]
    exact (W n hn).activity_2
  · have hNon : ∀ᶠ n in atTop, 0 ≤ (1+(s n:ℝ))^240*logDiscrepancy (G n) (q n) (d n) (z n) := by
      filter_upwards [hPos] with n hn
      have hOrder : Fintype.card (BlockVertices (q n) (d n)) = 2*q n*d n := by
        simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
        ring
      rw [show z n = (W n hn).x by exact dite_eq_left hn]
      exact mul_nonneg (by positivity) (logDiscrepancy_nonneg (G n) (lt_of_lt_of_le (by norm_num : 0<2) (hd n)) hOrder
        (hreg n) (W n hn).x_pos.le)
    have hU : ∀ᶠ n in atTop, (1+(s n:ℝ))^240*logDiscrepancy (G n) (q n) (d n) (z n) ≤ (t n)⁻¹ := by
      filter_upwards [hPos,hT.eventually (eventually_admissibleTransfer (64*240+1))] with n hn hA
      have H := (W n hn).gap_small_of_tie (G n) (hq n) (lt_of_lt_of_le (by norm_num : 0<2) (hd n)) (lt_of_lt_of_le (by norm_num : 0<4) (hk n))
        hn (h12 n) (hks n) (hreg n) (hTie n) hA
      rw [show z n = (W n hn).x by exact dite_eq_left hn]
      rw [← transferDefectBase_pow (s n),← pow_mul]
      change (t n)^(64*240)*logDiscrepancy (G n) (q n) (d n) (W n hn).x ≤ (t n)⁻¹
      have htn : 0 < t n := transferDefectBase_pos _
      calc
        _ ≤ (t n)^(64*240)*(1/(t n)^(64*240+1)) :=
          mul_le_mul_of_nonneg_left H.le (by positivity)
        _ = _ := by rw [pow_succ]; field_simp [htn.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv hNon hU

#print axioms growingTransfer
end KiwiLean.R552

