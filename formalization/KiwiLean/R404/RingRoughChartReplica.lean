import KiwiLean.R404.RingRoughSourceScale
import KiwiLean.R404.RingRoughSlope
import KiwiLean.R404.RingReplicaSmoothWindow
import KiwiLean.R404.RingReplicaPhaseMap

/-! Every sufficiently remote real mesh has a genuine chart in its
required size window, close on the whole compact disk. The threshold
may depend on the single source board. No choice of rotation or
dilation of the remote chart after its construction is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.RingTransfer

theorem chart_replica (charts : DomainCharts) {V : Set Site} (dom : Domain V) (D : DiskMap V)
    {N d ε : ℝ} (np : 0 < N) (size : N ≤ radius V) (upper : radius V < 2*N)
    (dp : 0 < d) (ep : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∃ U : Set Site, Domain U ∧ M ≤ radius U ∧ radius U < 2*M ∧
      |(radius V/N)^(5/4:ℝ)-(radius U/M)^(5/4:ℝ)| ≤ ε ∧
      ∃ E : DiskMap U, ∀ z : ℂ, ‖z‖ ≤ 1-d →
        dist (D.map z/(N:ℂ)) (E.map z/(M:ℂ)) ≤ panelMargin d := by
  obtain ⟨t,tp,t1,small,scale,near⟩ := source_fraction D np upper dp ep
  let u := (t+1)/2
  have tu : t < u := by unfold u; linarith
  have u1 : u < 1 := by unfold u; linarith
  let c := fun M : ℝ => M/(t*N)
  have lim : Tendsto c atTop atTop := tendsto_id.atTop_div_const (mul_pos tp np)
  filter_upwards [lim.eventually (smooth_replicas_window D dom tp tu u1.le),
    eventually_gt_atTop (0:ℝ)] with M replica mp
  let U := physicalBlowup (c M) (D.map '' closedBall 0 t)
  have cp : 0 < c M := div_pos mp (mul_pos tp np)
  have nz : (c M:ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  obtain ⟨board,_,cover,left,right⟩ := replica
  obtain ⟨E⟩ := charts U board
  have cmp : radius V/N ≤ radius U/M := by
    rw [le_div_iff₀ mp]
    calc radius V/N * M = c M * (t * radius V) := by unfold c; field_simp
         _ ≤ radius U := left
  have top : radius U/M ≤ radius V/(t*N) := by
    rw [div_le_iff₀ mp]
    calc radius U ≤ c M * (u * radius V) := right
         _ ≤ c M * radius V :=
           mul_le_mul_of_nonneg_left (mul_le_of_le_one_left D.pos.le u1.le) cp.le
         _ = radius V/(t*N)*M := by unfold c; ring
  have high := (div_lt_iff₀ mp).mp (top.trans_lt small)
  have low : M ≤ radius U := (one_le_div mp).mp (((one_le_div np).mpr size).trans cmp)
  have order := rpow_le_rpow (div_pos D.pos np).le cmp (by norm_num : (0:ℝ) ≤ 5/4)
  have cap := (rpow_le_rpow (div_pos E.pos mp).le top (by norm_num : (0:ℝ) ≤ 5/4)).trans_lt scale
  refine ⟨U,board,low,high,abs_le.mpr ⟨by linarith only [cap],by linarith only [order,ep]⟩,E,?_⟩
  let a := radius U/(c M * radius V)
  have pos := mul_pos cp D.pos
  have ta : t ≤ a := (le_div_iff₀ pos).mpr (by
    rw [mul_left_comm]; exact left)
  have au : a ≤ u := (div_le_iff₀ pos).mpr (by
    rw [mul_left_comm u]; exact right)
  let g := replicaTransition D E (c M)
  obtain ⟨reg,zero,range,slope⟩ := replica_transition_true D E cp u1.le cover
  have into : MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun z hz => ball_subset_closedBall ((ball_subset_ball u1.le) (range z (ball_subset_closedBall hz)))
  intro z hz
  have r1 : 1-d < 1 := by linarith
  have mem := mem_ball_zero_iff.mpr (hz.trans_lt r1)
  have pay := slope_near_one (tp.le.trans ta) (au.trans_lt u1) reg.1 zero into slope r1 hz
  have close := near z (ball_subset_closedBall mem) (g z) (into mem) (by
    rw [show 1-(1-d) = d by ring] at pay
    linarith only [pay,ta])
  have home : (c M:ℂ)⁻¹ * E.map z ∈ tileRegion V := by
    have raw := E.map_closure (ball_subset_closedBall mem)
    rw [closure_tiles] at raw
    obtain ⟨x,⟨w,hw,rfl⟩,eq⟩ := cover raw
    rw [← eq,inv_mul_cancel_left₀ nz]
    exact D.into (ball_subset_ball u1.le hw)
  have fix : D.map (g z)/((t:ℂ)*N) = E.map z/(M:ℂ) := by
    unfold g replicaTransition
    rw [D.right (subset_closure home)]
    unfold c
    push_cast
    have tc : (t:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
    have nc : (N:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    have mc : (M:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
    field_simp
  rwa [fix] at close

#print axioms chart_replica
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
