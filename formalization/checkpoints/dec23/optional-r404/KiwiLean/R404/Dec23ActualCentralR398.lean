import KiwiLean.R404.Dec23CentralRatioFromActualDisk
import KiwiLean.R398.SharpOneArm
/-! Optional prior import. The sharp disk-amplitude theorem is the
published R398 native theorem, not an axiom. Installing R398's wider
exact import cone is required for a combined native badge. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_atom_polynomial_floor :
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  obtain ⟨η,c,_d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact critical_polynomial_floor_from_disk hc (one.limit (lt_min hη zero_lt_one))

theorem true_cluster_strong_central {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨η,c,_d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact central_relative_from_actual_disk hc (one.limit (lt_min hη zero_lt_one)) scale

#print axioms critical_atom_polynomial_floor
#print axioms true_cluster_strong_central
end KiwiLean.R404.Triangular