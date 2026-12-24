import KiwiLean.R007.PacketCoordinates
/-! An exact equality of probabilities, with arbitrary accompanying raw
local marks, for replacing the original finite sheet by independent packet
and exterior coordinates. This is stronger than unmarked equality in law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

def packetTest {ι κ:Type} (t:ι→ℝ) (a b:ℝ) (k:ι→ℝ):Set (((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ)) :=
  {z|∀i,packetPredict t a b i z.1+z.2 i≤k i}

theorem packet_test_meas {ι κ:Type} [Countable ι] (t:ι→ℝ) (a b:ℝ) (k:ι→ℝ):
    MeasurableSet (@packetTest ι κ t a b k) := by
  simp only [packetTest,ofPred_forall]
  exact MeasurableSet.iInter fun i=>measurableSet_le
    (((packetPredict_meas t a b i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)) measurable_const

theorem packet_sum_ae {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t:ι→ℝ) (u:κ→Driving) {T a b:ℝ} (ha:0≤a) (hb:b≤T) (i:ι):
    (fun w=>packetPredict t a b i (sheetRead J (packetArgs t u a b) w) + J (outsidePacket T a b (t i)) w)
      =ᵐ[P] ⇑(J (interior T (t i))) := by
  rw [finite_packet_split ha hb,map_add]
  filter_upwards [packet_predict_ae J t u a b i,Lp.coeFn_add (J (packetLoad a b (t i))) (J (outsidePacket T a b (t i)))] with w eq e
  rw [eq,e];rfl

theorem marked_packet_test_law {Ω ι κ:Type} [MeasurableSpace Ω] [Countable ι] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T a b:ℝ} (ha:0≤a) (hb:b≤T) (t:ι→ℝ) (u:κ→Driving) (hu:∀i,sheetSupported (Ioc a b) (u i))
    (k:ι→ℝ) {S:Set ((κ⊕(ι⊕Bool))→ℝ)} (ms:MeasurableSet S) :
    let L:=sheetRead J (packetArgs t u a b);let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    P.real ((L ⁻¹' S) ∩ {w|∀i,J (interior T (t i)) w≤k i}) =
      ((P.map L).prod (P.map R)).real ((Prod.fst ⁻¹' S) ∩ packetTest t a b k) := by
  intro L R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  rw [←packet_joint_law law T a b t u hu]
  apply congrArg ENNReal.toReal
  change P _=(P.map (fun w=>(L w,R w))) _
  rw [Measure.map_apply (ml.prodMk mr) ((measurable_fst ms).inter (packet_test_meas t a b k))]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (packet_sum_ae J t u ha hb)] with w h
  apply propext
  change (L w∈S ∧ ∀i,J (interior T (t i)) w≤k i) ↔
         (L w∈S ∧ ∀i,packetPredict t a b i (L w)+R w i≤k i)
  exact and_congr_right fun _=>forall_congr' fun i=>by rw [show packetPredict t a b i (L w)+R w i=J (interior T (t i)) w from h i]
#print axioms marked_packet_test_law
end KiwiLean.R007.Gaussian
