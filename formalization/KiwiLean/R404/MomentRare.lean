import KiwiLean.R404.MomentBadBands

/-! # An inner annulus can be chosen arbitrarily small at negligible conditional cost -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open KiwiLean.R398 KiwiLean.R398.Arm Real GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical


theorem bands_rare {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {ρ a ε : ℝ} (pos : 0 < ρ) (ap : 0 < a) (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ R : ℝ in atTop, 1 ≤ ⌊δ*R⌋₊ ∧ ⌊δ*R⌋₊+1 < ⌊a*R⌋₊ ∧
      (siteLaw half).real (unsafeBand ⌊δ*R⌋₊ ⌊a*R⌋₊) ≤ ε * Clock.weight (Clock.diskExit (ρ*R)) := by
  obtain ⟨K,k1,fr⟩ := frozen_order dp order
  obtain ⟨L,l1,fv⟩ := Five.five_price dp order
  have kp := zero_lt_one.trans_le k1
  have lp := zero_lt_one.trans_le l1
  let D := 8*K*L/(a/2)^2
  let c := d/ρ^(5/4:ℝ)
  have cp : 0 < c := by unfold c;positivity
  have low := (order.dilate pos).lower (c/2) (half_lt_self cp)
  have small : Tendsto (fun δ : ℝ => D*δ^(3/4:ℝ)) (𝓝[>]0) (𝓝 0) := by
    have cont : ContinuousAt (fun δ : ℝ => D*δ^(3/4:ℝ)) 0 := by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using
      cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,small.eventually_lt_const
    (show 0 < ε * (c/2) by positivity),
    (eventually_lt_nhds (show (0:ℝ) < a/2 by positivity)).filter_mono nhdsWithin_le_nhds]
    with δ gp tiny size
  change 0 < δ at gp
  filter_upwards [floor_pair ap gp size,low,eventually_gt_atTop (0:ℝ)] with R h lo rp
  refine ⟨h.1,h.2.1,(unsafe_price k1 l1 fr (fv 0) h.1 (Nat.lt_of_succ_lt h.2.1)).trans ?_⟩
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos rp (5/4:ℝ))
  calc
    _ ≤ 8*K*L*(δ*R)^(3/4:ℝ)/(a/2*R)^2 * R^(5/4:ℝ) := by
      gcongr
      · exact Nat.floor_le (by positivity)
      · exact h.2.2
    _ = D*δ^(3/4:ℝ) := by
      have eq : R^(3/4:ℝ)*R^(5/4:ℝ) = R^2 := by rw [← rpow_add rp];norm_num
      rw [mul_rpow gp.le rp.le]
      unfold D
      field_simp
      rw [eq]
    _ ≤ ε * (c/2) := tiny.le
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left lo.le ep.le

#print axioms bands_rare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
