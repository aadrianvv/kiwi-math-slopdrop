import KiwiLean.R007.PacketTestLaw
/-! Full pushforward law for the raw packet coordinate and every actual
finite-window position. The event may be any Borel cylinder, not just
a constant barrier, and arbitrary local coordinates may be recorded. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem packet_cylinder_law {Ω ι κ:Type} [MeasurableSpace Ω] [Countable ι] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T a b:ℝ} (ha:0≤a) (hb:b≤T) (t:ι→ℝ) (u:κ→Driving) (hu:∀i,sheetSupported (Ioc a b) (u i))
    {S:Set (((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ))} (ms:MeasurableSet S) :
    let L:=sheetRead J (packetArgs t u a b);let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    P.real {w|(L w,(fun i=>J (interior T (t i)) w))∈S} =
      ((P.map L).prod (P.map R)).real {z|(z.1,(fun i=>packetPredict t a b i z.1+z.2 i))∈S} := by
  intro L R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  let V:=fun z:(((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ))=>(z.1,fun i=>packetPredict t a b i z.1+z.2 i)
  have mv:Measurable V:=measurable_fst.prodMk (Measurable.of_eval (fun i=>
    ((packetPredict_meas t a b i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)))
  rw [←packet_joint_law law T a b t u hu]
  apply congrArg ENNReal.toReal
  change P _=(P.map (fun w=>(L w,R w))) (V ⁻¹' S)
  rw [Measure.map_apply (ml.prodMk mr) (mv ms)]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (packet_sum_ae J t u ha hb)] with w h
  have E:(fun i=>packetPredict t a b i (L w)+R w i)=(fun i=>J (interior T (t i)) w):=funext h
  apply propext;change _ ↔ (L w,(fun i=>packetPredict t a b i (L w)+R w i))∈S
  rw [E]
#print axioms packet_cylinder_law
end KiwiLean.R007.Gaussian
