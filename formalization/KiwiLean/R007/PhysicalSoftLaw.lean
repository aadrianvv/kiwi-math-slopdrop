import KiwiLean.R007.PhysicalHardLaw
import KiwiLean.R007.FiniteSigns
/-! An arbitrary deterministic continuous barrier, in the coordinates and
orientation of the actual positive-minus-negative physical white noises. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem physical_shifted_path_mass {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (U:ℝ→ℝ→Ω→ℝ) (hc:∀T w,Continuous (fun t=>U T t w))
    (he:∀T t,(fun w=>(J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2)=ᵐ[P] U T t)
    {T:ℝ} (ht:0≤T) (b:ℝ→ℝ) (hb:Continuous b) :
    P {w|∀s∈Icc 0 T,0≤U T s w+b s} = P {w|∀q:ℚ,J (interior T (grid T q)) w≤b (grid T q)} := by
  let K : Set (ℚ → ℝ) := {y|∀q,-b (grid T q)≤y q}
  have km : MeasurableSet K := by
    simp only [K,ofPred_forall];exact MeasurableSet.iInter fun q=>measurableSet_le measurable_const (measurable_pi_apply q)
  let X := fun w (q : ℚ) => (J (physicalLoad T (grid T q)) w-J (whiteMirror (physicalLoad T (grid T q))) w)/sqrt 2
  let Y := fun w (q : ℚ) => J (interior T (grid T q)) w
  have E : P (X ⁻¹' K)=P (Y ⁻¹' K) := (physical_difference_joint law law T (grid T)).measure_mem_eq km
  refine (measure_congr (t:=X ⁻¹' K) ?_).trans (E.trans (sign_barriers law _ _))
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => he T (grid T q))] with w eq
  apply propext
  apply (nonnegative_grid_test ht ((hc T w).add hb)).symm.trans
  apply forall_congr'
  intro q
  change (0≤U T (grid T q) w+b (grid T q)) ↔ (-b (grid T q)≤X w q)
  have ex : X w q=U T (grid T q) w:=eq q
  rw [ex];constructor <;> intro H <;> linarith
#print axioms physical_shifted_path_mass
end KiwiLean.R007.Gaussian
