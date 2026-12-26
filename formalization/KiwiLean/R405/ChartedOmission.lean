import KiwiLean.R405.HurwitzOmission
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # A spherical limit cannot touch an omitted boundary point
The same *fixed* source disk works for the eventual whole sequence, not merely
for one approximation at a time. Compact target control takes care of using
an affine chart that is not globally uniformly continuous. The limit's
holomorphic chart read follows from Weierstrass, not an extra input. -/
namespace KiwiLean.R405
open Set Filter Function Metric Topology Complex

theorem common_target_chart_disk {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y]
    {U:Set ℂ} (hU:IsOpen U) {a:ℂ} (ha:a∈U) {V:Set Y} (hV:IsOpen V)
    {F:ℕ → ℂ → Y} {g:ℂ→Y} (hc:ContinuousOn g U) (hv:g a∈V)
    (hlim:TendstoLocallyUniformlyOn F g atTop U)
    (L:Y→ℂ) (hL:ContinuousOn L V) :
    ∃ r:ℝ,0<r ∧ ball a r⊆U ∧ MapsTo g (ball a r) V ∧
      (∀ᶠ n in atTop,MapsTo (F n) (ball a r) V) ∧
        TendstoLocallyUniformlyOn (fun n => L ∘ F n) (L ∘ g) atTop (ball a r) := by
  obtain ⟨e,he,hB⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv)
  have he4 : 0<e/4 := by positivity
  obtain ⟨T,hT,ht⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hlim _ he4 a ha
  rw [hU.nhdsWithin_eq ha] at hT
  have H := (hc a ha).continuousAt (hU.mem_nhds ha)
  have N : ∀ᶠ z in 𝓝 a, z∈U ∧ z∈T ∧ dist (g z) (g a)<e/4 := by
    filter_upwards [hU.mem_nhds ha,hT,H (ball_mem_nhds (g a) he4)] with z hz ht hz'
    exact ⟨hz,ht,hz'⟩
  obtain ⟨r,hr,hcap⟩ := Metric.mem_nhds_iff.mp N
  let K := closedBall (g a) (e/2)
  have hK : K⊆V := (closedBall_subset_ball (half_lt_self he)).trans hB
  have gh : MapsTo g (ball a r) K := fun z hz => by
    show dist (g z) (g a) ≤ e/2
    linarith [(hcap hz).2.2]
  have Fh : ∀ᶠ n in atTop,MapsTo (F n) (ball a r) K := by
    filter_upwards [ht] with n he'
    intro z hz
    show dist (F n z) (g a) ≤ e/2
    have hu := he' z (hcap hz).2.1
    rw [dist_comm] at hu
    linarith [dist_triangle (F n z) (g z) (g a),(hcap hz).2.2]
  have hu : ball a r⊆U := fun z hz => (hcap hz).1
  refine ⟨r,hr,hu,gh.mono_right hK,Fh.mono (fun _ h => h.mono_right hK),?_⟩
  exact ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hL.mono hK))
    |>.comp_tendstoLocallyUniformlyOn (hlim.mono hu) gh Fh

/-- In a chart at the purported omitted value, a locally nonconstant limit
does not acquire that value. In particular compact-open subsequential limits of
nonconstant self-maps of a Fatou component still live inside the component.
The analytic condition is only imposed on chart reads when they are defined. -/
theorem charted_limit_avoids {Y:Type*} [PseudoMetricSpace Y] [ProperSpace Y]
    {U:Set ℂ} (hU:IsOpen U) {a:ℂ} (ha:a∈U) {F:ℕ→ℂ→Y} {g:ℂ→Y}
    (hc:ContinuousOn g U) (hlim:TendstoLocallyUniformlyOn F g atTop U)
    {v:Y} {V:Set Y} (hV:IsOpen V) (hv:v∈V) (L:Y→ℂ) (hL:ContinuousOn L V) (hi:InjOn L V)
    (hA:∀ᶠ n in atTop,∀ z∈U, F n z∈V → AnalyticAt ℂ (L ∘ F n) z)
    (hmiss:∀ᶠ n in atTop,∀ z∈U, F n z≠v)
    (hnc:¬∀ᶠ z in 𝓝 a,g z=v) : g a≠v := by
  intro hv'
  obtain ⟨r,hr,hU',hg',hF',hL'⟩ := common_target_chart_disk hU ha hV hc (hv' ▸ hv) hlim L hL
  let W := ball a r
  have ha' : a∈W := mem_ball_self hr
  have hhol : ∀ᶠ n in atTop, ∀z∈W, AnalyticAt ℂ (L ∘ F n) z ∧ (L ∘ F n) z≠L v := by
    filter_upwards [hA,hmiss,hF'] with n han hn hf
    intro z hz
    exact ⟨han z (hU' hz) (hf hz),fun eq => hn z (hU' hz) (hi (hf hz) hv eq)⟩
  have hd := hL'.differentiableOn (hhol.mono fun _ e z hz => (e z hz).1.differentiableAt.differentiableWithinAt) isOpen_ball
  rcases hurwitz_omitted_value isOpen_ball (convex_ball a r).isPreconnected
      (hd.analyticOnNhd isOpen_ball) hhol hL' with H|H
  · apply hnc
    filter_upwards [ball_mem_nhds a hr] with z hz
    exact hi (hg' hz) hv (H z hz)
  · exact H a ha' (congrArg L hv')

#print axioms common_target_chart_disk
#print axioms charted_limit_avoids
end KiwiLean.R405
