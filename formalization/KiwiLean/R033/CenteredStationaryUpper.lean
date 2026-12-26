import KiwiLean.R033.CenteredUpperEscape
import KiwiLean.R033.PhysicalEscapeBound

/-! The iid probability of full-degree strict negativity is comparable
in both directions to the fourth power of stationary persistence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_stationary_upper (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) ≤
        b * (survival G.samples G.μ (log (terminalScale n) - log 2))^4 := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨C,cp,W,wp,ind,raw,_,noise,I,good⟩ :=
    raw_physical_Kac_family F ν H m0 m2 (lt_trans (by norm_num : (0:ℝ) < 3) hg) mom
  let : IsProbabilityMeasure W := wp
  exact centered_upper_of_escape F ν W raw ind noise G zero_lt_one
    (physical_escape_bound F ν H m2 W raw ind noise good hg cp I zero_lt_one zero_lt_one)

#print axioms centered_stationary_upper
end KiwiLean.R033
