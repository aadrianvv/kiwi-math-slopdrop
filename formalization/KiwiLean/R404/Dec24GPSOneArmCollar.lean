import KiwiLean.R404.Dec24GPSWiredCollarRadii
import KiwiLean.R404.Dec24GPSRecenteredDiskDomain
import KiwiLean.R398.ArmNormalize

/-! Uniformly central moving lattice vertices: increasing the microscopic
GPS outer radius by six (between the two endpoint shells) changes the true
wired one-arm probability at the observation site by a relative o(1).
The only estimate is the existing R398 uniform one-arm prefactor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

private theorem wlim {c η : ℝ} (pη : 0<η) (sup : UniformPrefactor c η)
    (U : ℕ→Set Site) (dom : ∀j,Domain (U j)) (grow : Tendsto (fun j=>radius (U j)) atTop atTop) :
    Tendsto (fun j=>weight (U j)) atTop (𝓝 c) := by
  obtain ⟨K,R0,_,bound⟩:=sup
  have decay : Tendsto (fun j=>K*(radius (U j))^(-η)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using ((tendsto_rpow_neg_atTop pη).comp grow).const_mul K
  rw [Metric.tendsto_nhds]
  intro ε ep
  filter_upwards [grow.eventually_ge_atTop R0,decay.eventually (gt_mem_nhds ep)] with j hj ej
  exact (bound _ (dom j) hj).trans_lt ej

private theorem radius_order {o : ℂ} {r : ℝ} (large : 32≤r) (central : ‖o‖≤r/3) :
    radius (gpsCenterDisk o (r-3)) ≤ radius (gpsCenterDisk o (r+3)) := by
  apply crad_mono (R:=2*r)
  · apply circle_region_inner
    rw [mem_ball,dist_zero_left]
    linarith only [central,large]
  · apply interior_mono
    intro w hw
    obtain ⟨s,h⟩:=mem_iUnion.mp hw
    obtain ⟨hs,t⟩:=mem_iUnion.mp h
    change dist (center s) o ≤ r-3 at hs
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨(show s∈gpsCenterDisk o (r+3) from hs.trans (by linarith)),t⟩⟩
  · intro w hw
    have H := circle_region_outer o (r+3) hw
    change dist w o ≤ r+3+1 at H
    rw [mem_closedBall,dist_zero_right]
    have h := dist_triangle w o 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith only [h,H,central,large]

theorem actual_wired_shells_same_price {c η : ℝ} (pc : 0<c) (pη : 0<η) (sup : UniformPrefactor c η)
    (r : ℕ→ℝ) (q : ℕ→Site) (grow : Tendsto r atTop atTop) (large : ∀j,32≤r j)
    (central : ∀j,‖center (q j)‖≤r j/3) :
    Tendsto (fun j => armProb (gpsCenterDisk (center (q j)) (r j+3)) /
                      armProb (gpsCenterDisk (center (q j)) (r j-3))) atTop (𝓝 1) := by
  let U:=fun j=>gpsCenterDisk (center (q j)) (r j-3)
  let V:=fun j=>gpsCenterDisk (center (q j)) (r j+3)
  let I:=fun j=>radius (U j)
  let O:=fun j=>radius (V j)
  have st j := wired_rim_radius_stability (large j) (central j)
  have io j : I j ≤ O j := radius_order (large j) (central j)
  have ip j : 0<I j := (show 0<r j/2 by linarith only [large j]).trans_le (st j).1
  have op j : 0<O j := (ip j).trans_le (io j)
  have gi : Tendsto I atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [grow.eventually_ge_atTop (2*b)] with j hj
    exact (show b≤r j/2 by linarith only [hj]).trans (st j).1
  have go : Tendsto O atTop atTop := tendsto_atTop_mono io gi
  have dU j : Domain (U j) := by
    apply lattice_circle_is_domain (by linarith only [large j])
    change dist (center 0) (center (q j)) ≤ _
    have z : center 0=0 := norm_eq_zero.mp (by rw [center_norm,euclideanRadius_zero])
    rw [z,dist_zero_left]
    linarith only [central j,large j]
  have dV j : Domain (V j) := by
    apply lattice_circle_is_domain (by linarith only [large j])
    have e : 0∈U j := (dU j).2.1
    change dist (center 0) (center (q j)) ≤ r j-3 at e
    exact e.trans (by linarith)
  have tail : Tendsto (fun j => 1+32/r j) atTop (𝓝 1) := by
    have h:=((tendsto_inv_atTop_zero.comp grow).const_mul (32:ℝ))
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add h
  have rel : Tendsto (fun j=>O j/I j) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
    · intro j
      exact (one_le_div (ip j)).mpr (io j)
    · intro j
      exact (div_le_iff₀ (ip j)).mpr (st j).2
  have pw : Tendsto (fun j=>(O j/I j)^armExponent) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using rel.rpow_const (p:=armExponent) (Or.inl one_ne_zero)
  have ratio := ((wlim pη sup V dV go).div (wlim pη sup U dU gi) pc.ne').div pw one_ne_zero
  rw [div_self pc.ne',div_one] at ratio
  apply ratio.congr
  intro j
  change (O j ^ armExponent * armProb (V j) / (I j ^ armExponent * armProb (U j))) /
    ((O j/I j)^armExponent) = armProb (V j)/armProb (U j)
  rw [Real.div_rpow (op j).le (ip j).le]
  field_simp [(Real.rpow_pos_of_pos (op j) armExponent).ne', (Real.rpow_pos_of_pos (ip j) armExponent).ne',
    (arm_pos (dU j)).ne']

#print axioms actual_wired_shells_same_price
end KiwiLean.R404.Triangular.RecordCross
end
