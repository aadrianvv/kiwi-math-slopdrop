import KiwiLean.R007.OrdinaryWallLimit
import KiwiLean.R007.OrdinaryModalRange

/-! Convert the side-scaled ordinary coefficient to the inverse-temperature
normalization used in the exact-area calculation. At modal Durfee ratio
log 2 the correction is precisely (log 2)^(-a). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT Gaussian
open scoped ENNReal NNReal Topology

theorem ordinary_modal_coefficient {a c : ℝ} (H : OrdinaryFamilyLimit (ordinaryNormalized a) b c)
    (M : ℕ → ℝ) (p : ∀ n, 0 < M n) (d : ℕ → ℕ)
    (large : Tendsto M atTop atTop) (modal : Tendsto (fun n => (d n:ℝ) / M n) atTop (𝓝 b)) :
    Tendsto (fun n => (M n)^a * signPrice (p n) (d n)) atTop (𝓝 (b^(-a) * c)) := by
  obtain ⟨dl,cap⟩ := modal_physical_range M p d large modal
  apply modal_power_transfer M p d large modal a c (fun n => signPrice (p n) (d n))
  have small : ∀ᶠ n in atTop, ∀ k ≤ d n, |(0 : ℝ)| ≤ k :=
    Eventually.of_forall (fun _ _ _ => by simp)
  apply (H.tendsto dl cap modal (fun _ _ => 0) small).congr
  intro n
  simp only [ordinaryNormalized,max_self,ordinary_mass_zero _ (p n)]
  rw [Real.rpow_def_of_pos (by positivity),mul_comm a]

#print axioms ordinary_modal_coefficient
end KiwiLean.R007.BlockFourier.Temperature
