import KiwiLean.S0003.NewtonUnique

/-! The normalized uniform shell is the unique probability of
least Newton energy on the closed unit ball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ} (hd : 3 ≤ d)
include hd

theorem closed_shell (z x : Space d) (e : dist x z ≤ 1) :
    (∫⁻ y, weight x y ∂surfaceLaw z) = 1 := by
  rcases e.lt_or_eq with h|h
  · exact shell_theorem hd z x h
  rw [dist_eq_norm] at h
  rw [← surface_minimal hd z]
  let _ : NeZero d := ⟨by omega⟩
  let f := fun u => ∫⁻ y, weight u y ∂surfaceLaw z
  have E : (fun _ : Space d => f x) =ᵐ[surfaceLaw z] f := by
    filter_upwards [surface_full z] with w hw
    unfold f
    rw [surface_potential,surface_potential,shell_limit hd,shell_limit hd]
    exact iSup_congr fun n => congrArg ENNReal.ofReal (radial (reg_pos n) (h.trans hw.symm))
  exact (by simp : f x = ∫⁻ _ : Space d, f x ∂surfaceLaw z).trans (lintegral_congr_ae E)

theorem ball_unique (z : Space d) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e : ∀ᵐ w ∂μ, w ∈ Metric.closedBall z 1) (u : energy μ ≤ 1) :
    μ = surfaceLaw z := by
  let _ : NeZero d := ⟨by omega⟩
  have p : energy μ = 1 :=
    le_antisymm u (by simpa using ball_energy hd z zero_lt_one _ e)
  have J : interaction μ (surfaceLaw z) = 1 := by
    unfold interaction
    rw [lintegral_congr_ae (g := fun _ => 1)
      (e.mono (fun x hx => closed_shell hd z x (Metric.mem_closedBall.mp hx)))]
    simp
  apply weight_eq μ _ hd
  unfold Saturated
  have S := surface_minimal hd z
  unfold energy at p S
  simp only [cost_eq,J,p,S]
  exact ⟨trivial,by finiteness⟩

end Newton
end KiwiLean.S0003
