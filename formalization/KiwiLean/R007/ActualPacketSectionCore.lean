import KiwiLean.R007.PacketCylinderLaw
import KiwiLean.R007.PacketSectionBound
import KiwiLean.R007.CentralShellGeometry
import KiwiLean.R007.RawPacketBudget
/-! Genuine finite-interval local-noise section estimate. The two
exports, not the supremum of Brownian noise on the packet, suffice.
All constants are shared by all windows, unit sub-packets, arbitrary
nonnegative barriers, and arbitrary extra local Gaussian observables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem packet_section_of_price {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T s D:ℝ},1≤T → 0≤s → s+1≤T → 0≤D →
    ∀{ι:Type} [Countable ι] (t k:ι→ℝ), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    P.real {w|∀i:{i//t i∉Icc s (s+1)},J (interior T (t i)) w≤k i+D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*P.real {w|∀i,J (interior T (t i)) w≤k i}) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let _L:=sheetRead J (packetArgs t u a b);let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    ∀x:((κ⊕(ι⊕Bool))→ℝ),(P.map R).real (Prod.mk x ⁻¹' packetTest t a b k)≤
      B*(1+exp (1/2)*packetRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i} := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  refine ⟨(4/3)*B,α,mul_pos (by norm_num) bp,ap,?_⟩
  intro T a b hT ha ab hb width ι κ inst t k u ht hk hu L R x
  let μ:=P.map L;let ν:=P.map R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  have : IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  let s:=clampedBase T a
  obtain ⟨hs,hs'⟩:=clamped_good hT a
  have cA:=clamped_cover (show a∈Icc 0 T from ⟨ha,ab.trans hb⟩) (show a∈Icc a (a+1) from ⟨le_rfl,by linarith⟩)
  have cB:=clamped_cover (show b∈Icc 0 T from ⟨ha.trans ab,hb⟩) (show b∈Icc a (a+1) from ⟨ab,width⟩)
  have floor:(3/4:ℝ)≤μ.real {y:((κ⊕(ι⊕Bool))→ℝ)| |y (.inr (.inr false))|<2 ∧ |y (.inr (.inr true))|<2} := by
    have ms:MeasurableSet {y:((κ⊕(ι⊕Bool))→ℝ)| |y (.inr (.inr false))|<2 ∧ |y (.inr (.inr true))|<2} :=
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const).inter
       (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const)
    rw [measureReal_def,Measure.map_apply ml ms]
    exact packet_replacement_mass law a b
  let A:= {w|∀i,J (interior T (t i)) w≤k i}
  have eqU:P.real A=(μ.prod ν).real (packetTest t a b k):=by
    let C:Set (((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ)) := {z|∀i,z.2 i≤k i}
    have Cmeas:MeasurableSet C := by
      simp only [C,ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_const
    exact packet_cylinder_law law ha hb t u hu Cmeas
  have outside:∀D:ℝ,0≤D→
      (μ.prod ν).real {z|∀i:{i//t i∉Icc s (s+1)}, packetPredict t a b i z.1+z.2 i ≤
        k i+D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*(μ.prod ν).real (packetTest t a b k) := by
    intro D d
    let C:Set (((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ)) := {z|∀i:{i//t i∉Icc s (s+1)},z.2 i≤k i+D*exp (-(1/2)*|t i-s|)}
    have mC:MeasurableSet C := by
      simp only [C,ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i.val).comp measurable_snd) measurable_const
    have eq:=packet_cylinder_law law ha hb t u hu mC
    exact eq.ge.trans ((G hT hs hs' d t k ht hk).trans_eq (congrArg (fun z=>B*(1+D)^α*z) eqU))
  have Q:=packet_section_price t k cA.1 ab cB.2 bp.le floor outside x
  exact Q.trans_eq (congrArg (fun z=>(4/3*B)*(1+exp (1/2)*packetRadius x)^α*z) eqU.symm)
#print axioms packet_section_of_price
end KiwiLean.R007.Gaussian
