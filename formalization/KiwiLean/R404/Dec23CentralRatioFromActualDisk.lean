import KiwiLean.R404.Dec23CentralRatioFromLateTail
import KiwiLean.R404.Dec23DirectCriticalTail
/-! Unregularized relative stability of actual exact cluster sizes. 
Only the sharp critical Euclidean one-arm limit enters. There is no
tail assumption, mass floor, near-critical GPS process, or four-arm
input in the terminal theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_polynomial_floor_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  obtain ⟨b,B,bp,_Bp,tail⟩:=RecordCross.critical_finite_tail_two_sided_from_disk hc lim
  exact critical_polynomial_of_disk_and_tail hc lim bp tail

theorem central_relative_from_actual_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_floor_from_disk hc lim
  exact central_ratio_of_polynomial_floor scale H0 floor

#print axioms critical_polynomial_floor_from_disk
#print axioms central_relative_from_actual_disk
end KiwiLean.R404.Triangular