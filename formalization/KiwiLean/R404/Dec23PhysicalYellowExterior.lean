import KiwiLean.R404.Dec23MeasuredFourierExterior
import KiwiLean.R404.Dec23YaoExteriorCriterion
import KiwiLean.R404.Dec23CriticalOneArmBand
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23UniformWindowUpgrade
/-! Literal exterior of the ranked leading atom (all signed biases
including 0 and 1, all polynomial weights) from a physical small P4
window, the critical disk amplitude, and actual subcritical yellow
circuits at Yao's measured correlation length. No noncritical cluster
size measurement or exterior slope appears among the assumptions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Filter MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Topology ENNReal

theorem actual_exterior_from_disk_four_yellow
    {b K c₁:ℝ}(bp:0<b)(K1:1≤K)(four:Clock.Window b K)(c₁p:0<c₁)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c₁))
    (A:ℝ→Set Config){a C c u:ℝ}(ap:0<a)(Cp:0<C)(cp:0<c)(up:0<u)
    (low:∀ᶠ R:ℝ in atTop,a≤R^(5/4:ℝ)*(siteLaw critical).real (A R))
    (yellow:∀p:Icc (0:ℝ) 1,0<(critical:ℝ)-(p:ℝ)→(critical:ℝ)-(p:ℝ)≤u→
      let L:=Yao.correlationLength (fun r=>(siteLaw critical).real (A r)) ((critical:ℝ)-(p:ℝ))
      ∀R:ℝ,L≤R→(siteLaw p).real (Yao.yellowCircuit R)ᶜ≤C*exp (-(c*R/L))):
    RawPhysicalExteriorPowers:=by
  have E:∃M D:ℝ,CriticalEnvelope M D:=critical_envelope_from_two_sided_order (a₀:=c₁/2) (B:=c₁+1) (half_pos c₁p)
    ((disk.eventually (eventually_gt_nhds (half_lt_self c₁p))).and (disk.eventually (eventually_lt_nhds (lt_add_one c₁)))|>.mono
       fun _ h=>⟨h.1.le,h.2.le⟩)
  obtain ⟨V,V1,W⟩:=four.uniform bp K1 1 zero_le_one
  obtain ⟨a₀,q,k,V₀,G⟩:=joint_geometry_from_disk_limit_and_four c₁p disk E zero_le_one V1 zero_lt_one W
  exact all_powers_from_measured_unit G (Yao.exterior_from_yellow_circuits A ap Cp cp up low yellow)

#print axioms actual_exterior_from_disk_four_yellow
end KiwiLean.R404.Triangular.RecordCross
end
