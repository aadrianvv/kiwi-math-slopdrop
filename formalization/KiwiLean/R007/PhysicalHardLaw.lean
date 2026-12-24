import KiwiLean.R007.PhysicalContinuous
import KiwiLean.P4a.WindowGrid
/-! Return the continuum comparison to its original physical cutoff. This is the survival probability for the literal difference of two independent physical white-noise integrals with weight min(1,k/x)/(2√k); the cutoff goes to infinity in the original scale. No assertion about unapproximated Boltzmann arrays is made. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem nonnegative_grid_test {T : ℝ} (hT : 0≤T) {Y : ℝ → ℝ} (hc : Continuous Y) :
    (∀ q : ℚ, 0 ≤ Y (grid T q)) ↔ ∀ s ∈ Icc 0 T, 0≤Y s := by
  simpa only [neg_nonpos] using grid_test hT (Y:=fun s => -Y s) hc.neg

theorem physical_positive_path_mass {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (U V:ℝ→ℝ→Ω→ℝ) (hc:∀T w,Continuous (fun t=>U T t w)) (cv:∀T w,Continuous (fun t=>V T t w))
    (he:∀T t,(fun w=>(J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2)=ᵐ[P] U T t)
    (ev:∀T t,t∈Icc 0 T→⇑(J (interior T t))=ᵐ[P] V T t) (T:ℝ) (ht:0≤T):
    P {w|∀s∈Icc 0 T,0≤U T s w}=P {w|∀s∈Icc 0 T,0≤V T s w} := by
  let K : Set (ℚ → ℝ) := {y | ∀ q, 0≤y q}
  have km : MeasurableSet K := by
    simp only [K,ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le measurable_const (measurable_pi_apply q)
  let X := fun w (q : ℚ) => (J (physicalLoad T (grid T q)) w-J (whiteMirror (physicalLoad T (grid T q))) w)/sqrt 2
  let Y := fun w (q : ℚ) => J (interior T (grid T q)) w
  have Hxy : P (X ⁻¹' K) = P (Y ⁻¹' K) := (physical_difference_joint law law T (grid T)).measure_mem_eq km
  refine (measure_congr (t:=X ⁻¹' K) ?_).trans (Hxy.trans (measure_congr ?_))
  · filter_upwards [ae_all_iff.mpr (fun q : ℚ => he T (grid T q))] with w eq
    apply propext
    exact (nonnegative_grid_test ht (hc T w)).symm.trans (forall_congr' fun i => by rw [←eq i])
  · filter_upwards [ae_all_iff.mpr (fun q : ℚ => ev T (grid T q) (grid_mem ht q))] with w eq
    apply propext
    exact (forall_congr' (p:=fun q => 0≤Y w q) (q:=fun q => 0≤V T (grid T q) w) (fun i => by change (0≤J (interior T (grid T i)) w) ↔ _;rw [eq i])).trans (nonnegative_grid_test ht (cv T w))
#print axioms physical_positive_path_mass
end KiwiLean.R007.Gaussian
