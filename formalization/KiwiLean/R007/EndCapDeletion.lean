import KiwiLean.R007.AccumulatedShellSupport
import KiwiLean.R007.DeletedUnitPrice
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
  let X := fun s=>⇑(J (interior T s))
  have floor (m : ℕ) : p≤P.real {w|∀ i : {i // j i=m},X (t i) w≤k i} := by
    have B := H hT (fun i : {i // j i=m}=>t i) m (fun i=>ht i) (fun i=>i.property)
    exact B.trans (measureReal_mono (fun w h i=>(h i).trans ((by norm_num : (-1:ℝ)≤0).trans (hk i)))
      (measure_ne_top P _))
  have all := accumulated_shell_floor (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T) t j k hp.le floor n
  exact delete_block_price (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T) t k (fun i=>j i<n)
    (pow_pos hp _) all
#print axioms finite_end_cap_deletion
end KiwiLean.R007.Gaussian
