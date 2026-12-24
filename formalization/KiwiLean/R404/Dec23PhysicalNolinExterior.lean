import KiwiLean.R404.Dec23MeasuredFourierExterior
import KiwiLean.R404.Dec23NolinDirectExterior
import KiwiLean.R404.Dec23CriticalOneArmBand
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23UniformWindowUpgrade
/-! Direct all-bias, every-polynomial exterior for the true finite-cluster
size atom. Only the critical one-arm and four-arm inputs, a small genuine
four-arm window, and the published upper product and minority axial
rhombus bound at Nolin's own characteristic length are used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Filter MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Topology ENNReal

theorem actual_exterior_from_disk_four_nolin
    {b K c₁:ℝ}(bp:0<b)(K1:1≤K)(four:Clock.Window b K)(c₁p:0<c₁)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c₁))
    {T:ℝ→Set Site}{C₄ d₄ ε A c:ℝ}
    (fourDisk:Clock.DiskInput T C₄ d₄)(Ap:0<A)(cp:0<c)(upper:Nolin.UpperAtFirstFailure ε)
    (tail:∀p:Icc (0:ℝ) 1,p≠critical→∀n:ℕ,0<n→
      Nolin.easyCross (Nolin.minority p) n≤A*exp (-(c*(n:ℝ)/(Nolin.crossingLength ε p:ℝ)))):
    RawPhysicalExteriorPowers:=by
  have E:∃M D:ℝ,CriticalEnvelope M D:=critical_envelope_from_two_sided_order (a₀:=c₁/2) (B:=c₁+1) (half_pos c₁p)
    ((disk.eventually (eventually_gt_nhds (half_lt_self c₁p))).and (disk.eventually (eventually_lt_nhds (lt_add_one c₁)))|>.mono
       fun _ h=>⟨h.1.le,h.2.le⟩)
  obtain ⟨V,V1,W⟩:=four.uniform bp K1 1 zero_le_one
  obtain ⟨a₀,q,k,V₀,G⟩:=joint_geometry_from_disk_limit_and_four c₁p disk E zero_le_one V1 zero_lt_one W
  exact all_powers_from_measured_unit G (Nolin.exterior_from_nolin_product_and_easy_decay fourDisk Ap cp upper tail)

#print axioms actual_exterior_from_disk_four_nolin
end KiwiLean.R404.Triangular.RecordCross
end
