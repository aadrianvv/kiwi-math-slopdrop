import KiwiLean.R007.ShellDeletionCore
import KiwiLean.R007.ShellSupport
/-! Removing both complete end caps of any fixed logarithmic size from an
actual surviving Gaussian window costs a uniform finite multiplicative
factor. The bound is uniform in the window, countable tested subset and
every nonnegative barrier; one shell can charge both ends together. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem finite_end_cap_deletion {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ p : ℝ,0<p ∧ p≤1 ∧ ∀ {T : ℝ},1≤T → ∀ {ι : Type} [Countable ι] (t : ι→ℝ)
      (k : ι→ℝ),(∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) → ∀ n : ℕ,
      P.real {w|∀ i : {i // ¬⌊endDepth T (t i)⌋₊<n},J (interior T (t i)) w≤k i} ≤
        (p^n)⁻¹*P.real {w|∀ i,J (interior T (t i)) w≤k i} := by
  obtain ⟨p,hp,p1,H⟩ := shell_support law
  refine ⟨p,hp,p1,?_⟩
  intro T hT ι _ t k ht hk n
  let j := fun i=>⌊endDepth T (t i)⌋₊
  exact shell_deletion_core (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T) t j k hk hp
    (fun m=>H hT (fun i:{i//j i=m}=>t i) m (fun i=>ht i) (fun i=>i.property)) n
end KiwiLean.R007.Gaussian
