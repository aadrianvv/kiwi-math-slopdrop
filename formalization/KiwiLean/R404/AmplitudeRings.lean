import KiwiLean.R404.DiskCompare
import KiwiLean.R404.AmplitudePainted

/-! # The amplitude test given ordinary four-arm annuli

The numerator observes the increment of a domain crossing under a
solid square change from black to white. The conditioning uses no
interior colors or choices of their values. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
open GPSPlane.Cutoff.Moment

def ringExperiment (ρ : ℝ) : Tests := fun δ η N Q =>
  Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0}) (switched ⌊δ*N⌋₊ Q) *
    (radius Q.sites/N)^(5/4:ℝ)

theorem ring_accurate (charts : DomainCharts) {d ρ : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (pos : 0 < ρ) (small : ρ ≤ 1/10000) : Accurate (diskMass ρ) (ringExperiment ρ) := by
  intro ε ep
  have scaledOrder := order.dilate pos
  obtain ⟨U,up,high⟩ := scaledOrder.upper
  have low := scaledOrder.lower 0 (by positivity)
  let c := ε/2/(U*2^(5/4:ℝ))
  have cp : 0 < c := by unfold c;positivity
  filter_upwards [square_rep.accurate charts dp order pos small _ (half_pos ep)] with δ good
  filter_upwards [good,Rim.compare dp order charts pos 1 cp] with η test cost
  filter_upwards [test,high,low,cost,eventually_gt_atTop (0:ℝ)] with N close hi lo pay np
  intro Q m
  let p := (5/4:ℝ)
  let a := (radius Q.sites/N)^p
  have rp := radius_pos m.1
  have l : 0 < diskMass ρ N := lo
  have u : diskMass ρ N ≤ U := hi.le
  have ap : 0 < a := by unfold a;positivity
  have cap : a ≤ 2^p := rpow_le_rpow (by positivity)
    ((div_le_iff₀ np).mpr m.2.2.le) (by unfold p;positivity)
  have bd := pay (by simp : ({0} : Finset Site).card ≤ 1) (single_sep _) (switched ⌊δ*N⌋₊ Q)
  have step : |diskMass ρ N * experiment switched ρ δ η N Q -
      diskMass ρ N * ringExperiment ρ δ η N Q| ≤ ε/2 := by
    unfold ringExperiment experiment reading
    rw [← mul_sub,← sub_mul,abs_mul,abs_of_pos l,abs_mul,abs_of_pos ap]
    apply (mul_le_mul u (mul_le_mul bd cap ap.le cp.le)
      (mul_nonneg (abs_nonneg _) ap.le) up.le).trans_eq
    change U*(ε/2/(U*2^p)*2^p) = ε/2
    field_simp
  rw [abs_sub_comm] at step
  exact (abs_sub_le _ _ _).trans ((add_le_add step (close Q m)).trans_eq (by ring))

theorem sharp_of_rings (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (input : Stable (ringExperiment ρ)) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c := by
  obtain ⟨d,dp,order⟩ := disk_order charts
  have scaled := order.dilate pos
  obtain ⟨U,_,hi⟩ := scaled.upper
  have p : 0 < d/ρ^(5/4:ℝ) := by positivity
  obtain ⟨a,ap,tend⟩ := limit charts (half_pos p)
    ((scaled.lower _ (half_lt_self p)).mono fun _ h => h.le)
    (hi.mono fun _ h => h.le) (ring_accurate charts dp order pos small) input
  have lim : Tendsto (fun R : ℝ => R/ρ) atTop atTop :=
    tendsto_id.atTop_div_const pos
  refine ⟨ρ^(5/4:ℝ)*a,by positivity,?_⟩
  apply ((tend.comp lim).const_mul (ρ^(5/4:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  dsimp only [Function.comp_apply,diskMass]
  rw [mul_div_cancel₀ _ pos.ne',div_rpow rp.le pos.le]
  field_simp

#print axioms sharp_of_rings
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
