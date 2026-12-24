import KiwiLean.R404.Dec23CriticalPolynomialJoin
import KiwiLean.R404.Dec23CriticalExactUpper
import KiwiLean.R404.Dec23CriticalTailTwoSided

/-! No probabilistic input is asserted here. To replay this optional
adapter, build the published R398 provider and both independently proved
R404 critical estimates. See the accompanying scope record for build status. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_all_n_polynomial_floor :
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  obtain ⟨a,B,ap,_,tail⟩:=critical_tail_sharp_two_sided
  obtain ⟨C,C0,first⟩:=critical_local_difference_upper 1
  exact critical_polynomial_from_tail_and_first_difference ap C0 tail first

theorem unregularized_true_critical_subwindow {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨H,H0,h⟩:=critical_all_n_polynomial_floor
  exact central_ratio_of_polynomial_floor scale H0 h

#print axioms critical_all_n_polynomial_floor
#print axioms unregularized_true_critical_subwindow
end KiwiLean.R404.Triangular
