import KiwiLean.R033.PathLaw
import KiwiLean.R033.ContinuousCut
import KiwiLean.P4b.ShiftBarrier
import KiwiLean.P4b.GridPersistence
import KiwiLean.P4b.OrthantEnergy
/-! Genuine persistence comparison, including the complete continuum of
test times, not merely an order between the two covariance expressions.
Each finite cut-off window dominates the stationary zero-barrier test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P4b KiwiLean.P4b.Gauss Real
open scoped ENNReal ProbabilityTheory Topology
theorem finite_window_dominates {a b:ℝ} (ha:0≤a) (ab:a<b) (L:PathLaw stationary)
    (Q:PathLaw (windowKernel a b)) {ι:Type} [Fintype ι] (t:ι→ℝ) (c:ι→ℝ) (hc:∀i,0≤c i) :
    Orthant (fun ω i=>L.X (t i) ω) L.μ c ≤ Orthant (fun ω i=>Q.X (t i) ω) Q.μ c := by
  let σ:=windowScale a b
  let S:=fun ω i=>σ (t i)*L.X (t i) ω
  let V:=fun ω i=>Q.X (t i) ω
  have p:=slepian_barrier (L.scaled σ t) (Q.grid t) (fun i=>by rw [window_diag _ ab];simp [σ,stationary,sq])
    (fun i j=>window_comparison _ _ ab) c
  have mS:AEMeasurable S L.μ:=Measurable.aemeasurable (Measurable.of_eval fun i=>(L.meas _).const_mul _)
  have mV:AEMeasurable V Q.μ:=(gaussian_grid Q.gaussian t).aemeasurable
  rw [←orthant_law mS,←orthant_law mV] at p
  refine le_trans (measureReal_mono ?_) p
  intro ω h i
  exact (mul_le_mul_of_nonneg_left (h i) (scale_pos _ ab).le).trans
    (mul_le_of_le_one_left (hc i) (scale_le_one (t i) ha ab))

theorem window_dominates {a b:ℝ} (ha:0≤a) (ab:a<b) (L:PathLaw stationary)
    (Q:PathLaw (windowKernel a b)) {T:ℝ} (ht:0≤T) :
    survival L.samples L.μ T ≤ survival Q.samples Q.μ T := by
  have grid (s:Finset ℝ) : gridProb L.samples L.μ s ≤ gridProb Q.samples Q.μ s := by
    exact finite_window_dominates ha ab L Q (fun i:↥s=>(i:ℝ)) 0 (fun _=>le_rfl)
  have h:=survival_le_of_grid (X:=L.samples) (Y:=Q.samples) ht (show (0:ℝ)≤1 by norm_num)
    L.meas (ae_of_all _ L.cont) Q.meas (ae_of_all _ Q.cont) (fun s _=>by simpa only [Real.rpow_one] using grid s)
  simpa only [Real.rpow_one] using h

theorem actual_window_dominates {a b:ℝ} (ha:0≤a) (ab:a<b) :
    ∃ (L:PathLaw stationary) (Q:PathLaw (windowKernel a b)),
      ∀T:ℝ,0≤T→survival L.samples L.μ T≤survival Q.samples Q.μ T := by
  obtain ⟨L⟩:=path_exists continuous_stationary_reference
  obtain ⟨Q⟩:=path_exists (continuous_window_reference ha ab.le)
  exact ⟨L,Q,fun _ ht=>window_dominates ha ab L Q ht⟩
#print axioms finite_window_dominates
#print axioms actual_window_dominates
end KiwiLean.R033
