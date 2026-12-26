import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular
/-! Honest cutoff of a test known only in a physical chart. No global
continuity or differentiability of the original totalized chart is assumed.
Both the values and the actual derivatives agree on the compact core. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Function
open scoped Topology ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem local_chart_smooth_cutoff {K U:Set H} (kc:IsCompact K) (uo:IsOpen U) (ku:K⊆U)
    (F:H→ℝ) (smooth:ContDiffOn ℝ 1 F U):
    ∃ B:H→ℝ,ContDiff ℝ 1 B ∧ HasCompactSupport B ∧
      ∀x∈K,B =ᶠ[𝓝 x] F :=by
  obtain ⟨V,vo,kv,vu,vc⟩:=exists_open_between_and_isCompact_closure kc uo ku
  obtain ⟨W,wo,kw,wv,_⟩:=exists_open_between_and_isCompact_closure kc vo kv
  obtain ⟨χ,χc,_,χs,χone⟩:=exists_contDiff_support_eq_eq_one_iff (n:=1) vo isClosed_closure wv
  let B:=fun x=>χ x*F x
  have Bc:ContDiff ℝ 1 B:=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h:x∈U
    · exact χc.contDiffAt.mul ((smooth x h).contDiffAt (uo.mem_nhds h))
    · have h':x∈(closure V)ᶜ:=fun z=>h (vu z)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h'] with y hy
      have hy':y∉support χ:=by rw [χs];exact fun z=>hy (subset_closure z)
      rw [notMem_support] at hy'
      simp only [B,hy',zero_mul]
  have Bs:support B⊆V:=by
    intro y hy
    rw [←χs]
    exact left_ne_zero_of_mul (show χ y*F y≠0 from hy)
  have hc:HasCompactSupport B:=vc.of_isClosed_subset isClosed_closure (closure_mono Bs)
  refine ⟨B,Bc,hc,?_⟩
  intro x hx
  filter_upwards [wo.mem_nhds (kw hx)] with y hy
  simp only [B,(χone y).mp (subset_closure hy),one_mul]

theorem local_chart_derivative_read {K U:Set H} (kc:IsCompact K) (uo:IsOpen U) (ku:K⊆U)
    (F:H→ℝ) (smooth:ContDiffOn ℝ 1 F U):
    ∃ B:H→ℝ,ContDiff ℝ 1 B ∧ ∀x∈K,B x=F x ∧ fderiv ℝ B x=fderiv ℝ F x :=by
  obtain ⟨B,h,_,loc⟩:=local_chart_smooth_cutoff kc uo ku F smooth
  exact ⟨B,h,fun x hx=>⟨(loc x hx).self_of_nhds,(loc x hx).fderiv_eq⟩⟩

#print axioms local_chart_smooth_cutoff
#print axioms local_chart_derivative_read
end KiwiLean.S0003
