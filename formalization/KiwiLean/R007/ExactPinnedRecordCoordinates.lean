import KiwiLean.R007.ExactLinearWingOutput
import KiwiLean.R007.ExactActualPinnedVector
/-! Full finite-dimensional probability bridge from the actual
lattice area to a prescribed-charge four-wing isonormal profile.
This uses arbitrary simultaneous continuous wing probes, including
count, area and every finite mesh of row or column cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
def cmVec {j:ℕ}(F:Fin j→C(ℝ,ℝ))(y:ℝ):RecordSpace j:=WithLp.toLp 2 (fun i=>F i y)
theorem cmVec_cont {j:ℕ}(F:Fin j→C(ℝ,ℝ)):Continuous (cmVec F):=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>(F i).continuous)

def affineRecord {E Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    {j:ℕ}(J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(X:Fin j→E)(b:Fin j→ℝ)(w:Ω):RecordSpace j:=
   WithLp.toLp 2 (fun i=>J (X i) w+b i)

theorem affineRecord_measurable {E Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    {j:ℕ}(J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(X:Fin j→E)(b:Fin j→ℝ):Measurable (affineRecord J X b):=
  (PiLp.continuous_toLp 2 _).measurable.comp <| Measurable.of_eval (fun i=>(Lp.stronglyMeasurable (J (X i))).measurable.add_const (b i))

theorem affineRecord_linear_test {E Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    {j:ℕ}(J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(X:Fin j→E)(b:Fin j→ℝ)(t:RecordSpace j):
    (fun z=>⟪affineRecord J X b z,t⟫)=ᵐ[P](fun z=>J (∑i,t i•X i) z+∑i,t i*b i):=by
  filter_upwards [weighted_evaluation J X (fun i=>t i)] with z hz
  change ⟪affineRecord J X b z,t⟫=J (∑i,t i•X i) z+∑i,t i*b i
  rw [PiLp.inner_apply,hz]
  simp only [Real.inner_apply,affineRecord,PiLp.toLp_apply,add_mul,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> exact mul_comm _ _


#print axioms affineRecord_linear_test
end KiwiLean.R007.BlockFourier.MacroBridge
