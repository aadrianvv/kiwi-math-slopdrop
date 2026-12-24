import KiwiLean.R007.CentralShellSupport
import KiwiLean.R007.GaussianManyBlocks
import KiwiLean.R007.ClippedGeometricBudget
/-! The uniform relative cost of a noise-resampling bump around *any* local
sheet, including near the edge. The baseline may be a nonconstant soft barrier.
This gives the polynomial factor needed for the conditioning estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law

theorem central_soft_polynomial {η : ℝ} (hη : 0<η) :
    ∃ B α : ℝ, 0<B ∧ 0≤α ∧ ∀ {T D s : ℝ}, 1≤T → 0≤D → s∈Icc 0 T →
    ∀ {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i, t i∈Icc 0 T) → (∀ i, 0≤k i) →
    P.real {w | ∀ i, J (interior T (t i)) w ≤ k i + D*exp (-η*|t i-s|)} ≤
      B*(1+D)^α*P.real {w | ∀ i, J (interior T (t i)) w ≤ k i} := by
  obtain ⟨p,hp,p1,H⟩ := central_shell_support law
  let c := -log p
  let L := 1+1/(1-exp (-η))
  have hc : 0≤c := neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨exp (c*L),c/η,exp_pos _,div_nonneg hc hη.le,?_⟩
  intro T D s hT hD hs ι _ t k ht hk
  let zone (i : ι) := ⌊|t i-s|⌋₊
  let n := ⌊T⌋₊+1
  let e (j : ℕ) := D * (exp (-η))^j
  have inside (i : ι) : zone i<n := Nat.lt_succ_of_le (Nat.floor_mono (center_depth_mem (ht i) hs).2)
  have scalar (i : ι) : D*exp (-η*|t i-s|) ≤ e (zone i) := by
    apply mul_le_mul_of_nonneg_left _ hD
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    rw [mul_comm (zone i : ℝ)]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (center_depth_mem (ht i) hs).1) (neg_nonpos.mpr hη.le)
  have S := finite_block_comparison (eval_process law (interior T)) (fun _ => eval_meas J _)
    (fun _ => eval_mean law _) (finite_covariance_nonnegative law T) t k zone e n
    (fun i _ => hk i) (fun j _ => mul_nonneg hD (pow_nonneg (exp_pos _).le j)) hp p1
    (fun j _ => H hT (fun i : {i // zone i=j} => t i) s j (fun i => ht i) (fun i => i.property))
  have M := clipped_exponential_budget hD hη n
  apply (measureReal_mono (s₂:={w | ∀ i, J (interior T (t i)) w ≤ k i + if zone i<n then e (zone i) else 0}) ?_ (measure_ne_top P _)).trans
  · refine S.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    calc
      _ ≤ exp (c*(log (1+D)/η+1+1/(1-exp (-η)))) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left M hc)
      _ = exp (c*L)*(1+D)^(c/η) := by
        rw [Real.rpow_def_of_pos (by positivity : 0<1+D),←exp_add]
        dsimp [L];congr 1;ring
  · intro w hw i
    rw [if_pos (inside i)]
    exact (hw i).trans ((by linarith only [scalar i] : k i+D*exp (-η*|t i-s|) ≤ k i+e (zone i)))

#print axioms central_soft_polynomial
end KiwiLean.R007.Gaussian
