import KiwiLean.R404.AmplitudeWindow

/-! # Nontriviality and boundedness of the angular comparison -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
variable {N M K D T δ τ : ℝ} {Q : Quad}

theorem support_base (charts : DomainCharts) (tp : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, Supports N (4*τ) K scaled := by
  obtain ⟨K,kp,h⟩ := pivotal_lower charts markedCardy (by positivity : 0 < 4*τ)
  obtain ⟨L,le⟩ := eventually_atTop.mp h
  refine ⟨K,kp,?_⟩
  filter_upwards [eventually_ge_atTop L] with N ln
  intro Q m
  have rp := radius_pos m.1
  by_cases small : mass 1 Q.offsets ≤ 4*τ
  · exact (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr small)).trans
      (mul_nonneg measureReal_nonneg (by positivity))
  have bound := le _ (ln.trans m.2.1) Q m.1 rfl (le_of_not_ge small)
  rw [rpow_neg rp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at bound
  exact (mul_le_of_le_one_right kp.le
    ((sub_le_self _ (by positivity)).trans (mass_le_one (marked_apart m.1) zero_le_one))).trans bound

theorem regular_window (charts : DomainCharts) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
      ∃ Q : Quad, Window N Q ∧ c < mass 1 Q.offsets := by
  have p := mass_pos 1 Cardy.regular
  have low := (mass_cont regular_apart).eventually (lt_mem_nhds (half_lt_self p))
  obtain ⟨ε,ep,bound⟩ := Metric.eventually_nhds_iff.mp low
  have vanish : Tendsto (fun R : ℝ => tileConstant * R^(-holder)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,le⟩ := eventually_atTop.mp ((vanish.eventually_lt_const (half_pos ep)).and
    (vanish.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)))
  refine ⟨_,half_pos p,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (2:ℝ)] with N ln large
  let V := disk (3*N/2)
  have dom : Domain V := disk_domain (by linarith)
  obtain ⟨rl,ru⟩ := radius_disk (by linarith : 1 < 3*N/2)
  have lo : N ≤ radius V := by unfold V;linarith
  have hi : radius V < 2*N := by unfold V;linarith
  obtain ⟨tiny,small⟩ := le _ (ln.trans lo)
  obtain ⟨M⟩ := charts _ dom
  let P : Pointed V := ⟨M,1,norm_one⟩
  obtain ⟨s,_,corner,_⟩ := P.corner_near dom 0
  let D := P.repoint s
  have tip : Corner (D.edge 0) := by unfold D; rwa [P.repoint_edge,add_zero]
  have pos := mul_pos tileConstant_pos (rpow_pos_of_pos M.pos (-holder))
  obtain ⟨a,_,tag,_,pins,_⟩ := D.choose_pair dom M.power_mesh pos small.le
  have near := D.pins_near M.power_mesh pos small.le pins regular_central
  have marked : MarkedQuad (D.quad dom a) := ⟨_,dom,D,a,tip,tag,rfl⟩
  exact ⟨_,⟨marked,lo,hi⟩,bound (y := a) (by rw [dist_eq_norm];linarith only [near,tiny])⟩

theorem support_bounded (charts : DomainCharts) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
      ∃ B : ℝ, ∀ {K : ℝ}, Supports N (4*τ) K scaled → K ≤ B := by
  obtain ⟨c,cp,reg⟩ := regular_window charts
  filter_upwards [(eventually_lt_nhds (by positivity : 0 < c/4)).filter_mono
    nhdsWithin_le_nhds] with τ tp
  filter_upwards [reg] with N h
  obtain ⟨Q,m,massive⟩ := h
  have pos : 0 < mass 1 Q.offsets - 4*τ := by linarith
  exact ⟨scaled Q / (mass 1 Q.offsets - 4*τ),fun {_} ok => (le_div_iff₀ pos).mpr (ok Q m)⟩

#print axioms support_bounded
#print axioms support_base
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
