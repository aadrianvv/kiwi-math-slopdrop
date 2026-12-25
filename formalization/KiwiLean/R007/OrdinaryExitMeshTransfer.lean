import KiwiLean.R007.OrdinaryExitObservation
import KiwiLean.R007.EndCapProbeStability

/-! A moving mesh on the actual right Gaussian cells can be read using
fixed compact observations. The error is small relative to the retained
wall probability, uniformly over the wall. The reserve channel is then
read under its independent unrestricted law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

def shiftedExitRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (R ε θ x : ℝ) (m : ℕ) (z : Ω) : ℝ :=
  J (whiteShift (log ((m : ℝ)+1) - R) (exitLimitLoad reserve R ε θ x)) z

theorem retained_exit_mesh_transfer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {I : Type} [Fintype I] {m : ℕ → ℕ} {k : I → ℕ → ℕ}
    {M : ℕ → ℝ} {x : I → ℝ} {ε θ : ℝ}
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (cut : ∀ i, Tendsto (fun n => (k i n : ℝ) / ((m n : ℝ)+1)) atTop (𝓝 (x i)))
    (reserve : Bool) {R : ℕ} (width : exp (-(R : ℝ)) ≤ ε)
    {δ η : ℝ} (dp : 0 < δ) (hp : 0 < η) :
    ∀ᶠ n in atTop, ∀ {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      (P.restrict A).real {z | ∃ i, δ ≤ |ordinaryExitRead J reserve (m n) (M n) ε (k i n) z -
        shiftedExitRead J reserve R ε θ (x i) (m n) z|} ≤ P.real A * η := by
  obtain ⟨C,_,S⟩ := genuine_cap_stencil_stability law R
  let U := fun n i => ordinaryExitError reserve R ε θ (x i) (m n) (M n) (k i n)
  have ep := (exp_pos _).trans_le width
  have E := ordinary_exit_mesh_energy ml cap heat tp cut ep reserve R
  have small : Tendsto (fun n => C * sqrt (∑ i, ‖U n i‖^2) / δ) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,zero_div,U] using (E.sqrt.const_mul C).div_const δ
  filter_upwards [small.eventually (gt_mem_nhds hp)] with n hn
  intro ι _ t h T time times levels A
  have supp (i : I) : sheetSupported (capSupport T R) (U n i) := by
    have H := ordinary_exit_error_supported reserve width θ (x i) (m n) (M n) (k i n)
    filter_upwards [H] with z hz out
    exact hz (fun p => out (Or.inr p))
  have ev : ∀ᵐ z ∂P, ∀ i, J (U n i) z = ordinaryExitRead J reserve (m n) (M n) ε (k i n) z -
      shiftedExitRead J reserve R ε θ (x i) (m n) z :=
    ae_all_iff.mpr fun i => ordinary_exit_error_ae J reserve R ε θ (x i) (m n) (M n) (k i n)
  have eq : {z | ∃ i, δ ≤ |ordinaryExitRead J reserve (m n) (M n) ε (k i n) z -
      shiftedExitRead J reserve R ε θ (x i) (m n) z|} =ᵐ[P.restrict A]
      {z | ∃ i, δ ≤ |J (U n i) z|} := by
    filter_upwards [ae_restrict_of_ae ev] with z hz
    simp only [hz]
  rw [measureReal_congr eq]
  apply (S t h (U n) time times levels supp dp).trans
  rw [mul_assoc,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using hn.le) measureReal_nonneg

#print axioms retained_exit_mesh_transfer
end KiwiLean.R007.Gaussian
