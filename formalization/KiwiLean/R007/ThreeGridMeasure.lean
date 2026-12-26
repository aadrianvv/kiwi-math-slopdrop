import KiwiLean.R007.ThreeGridBarrier
import KiwiLean.R007.CoupledReference
/-! Replacing the one physical observation grid by three independently clipped
grids is exactly law preserving, for every continuous deterministic wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem three_grid_measure {Ω :Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {L S : ℝ} (hL : 0≤L) (hS : 0≤S)
    {b:ℝ→ℝ} (hb: Continuous b) :
    let T:=L+S+L
    P.real {w|∀q : ℚ,J (interior T (grid T q)) w≤b (grid T q)} =
       P.real {w|∀i,J (interior T (capTime L S i)) w≤b (capTime L S i)} := by
  intro T
  have ht:0≤T:=add_nonneg (add_nonneg hL hS) hL
  obtain ⟨B,U,hm,hc,he,hu,hsplit⟩:=coupled_continuous_reference law T
  apply congrArg ENNReal.toReal;apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun q:ℚ=>hu (grid T q) (grid_mem ht q)),
    ae_all_iff.mpr (fun i:CapIndex=>hu (capTime L S i) (cap_time_mem hL hS i))] with w eq ea
  apply propext
  refine (forall_congr' (fun q=>by rw [eq q])).trans ?_
  refine Iff.trans ?_ ((three_grid_test hL hS (hc w).2 hb).symm.trans (forall_congr' (fun i=>by rw [ea i])))
  simpa only [sub_nonpos] using grid_test ht (Y:=fun y => U y w-b y) ((hc w).2.sub hb)
#print axioms three_grid_measure
end KiwiLean.R007.Gaussian
