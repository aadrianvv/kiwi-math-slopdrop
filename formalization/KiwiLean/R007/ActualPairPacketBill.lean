import KiwiLean.R007.PacketMomentTensor
import KiwiLean.R007.RawLocalConditionalMoments
/-! Genuine joint local price for the ordered two-partition comparison.
This concerns two *independent difference sheets*; the auxiliary law can
contain both complementary sum sheets and the packet uniforms. It does not
assume the two partition survival events are independent after decoding. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

structure PriceWindow (ι κ:Type) where
  T : ℝ
  a : ℝ
  b : ℝ
  t : ι→ℝ
  k : ι→ℝ
  u : κ→Driving
  T_one : 1≤T
  a_nonneg : 0≤a
  ab : a≤b
  bT : b≤T
  width : b≤a+1
  times : ∀i,t i∈Icc 0 T
  levels : ∀i,0≤k i
  support : ∀i,sheetSupported (Ioc a b) (u i)

namespace PriceWindow
variable {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω}
def packet (w:PriceWindow ι κ) (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)):=sheetRead J (packetArgs w.t w.u w.a w.b)
def accept (w:PriceWindow ι κ) (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)):Set Ω:=
  {x|∀i,J (interior w.T (w.t i)) x≤w.k i}
def law (w:PriceWindow ι κ) (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)):=P.map (w.packet J)
def kept (w:PriceWindow ι κ) (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)):=
  (P.restrict (w.accept J)).map (w.packet J)
end PriceWindow

theorem single_price_window {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃K:ℝ≥0∞, K≠⊤ ∧ ∀{ι κ:Type} [Countable ι] (w:PriceWindow ι κ),
      PacketL2Bill (w.kept J) (w.law J) (P (w.accept J)*K):=by
  obtain ⟨K,hK,H⟩:=actual_raw_local_moments law
  exact ⟨K,hK,fun w=>H w.T_one w.a_nonneg w.ab w.bT w.width w.t w.k w.u w.times w.levels w.support⟩

theorem actual_two_sheet_packet_bill {Ω₁ Ω₂:Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁:Measure Ω₁} [IsProbabilityMeasure P₁]{P₂:Measure Ω₂} [IsProbabilityMeasure P₂]
    {J₁:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P₁)} {J₂:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P₂)}
    (law₁:∀u,HasLaw ⇑(J₁ u) (gaussianReal 0 (‖u‖₊^2)) P₁)
    (law₂:∀u,HasLaw ⇑(J₂ u) (gaussianReal 0 (‖u‖₊^2)) P₂):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀{ι κ ι' κ':Type} [Countable ι] [Countable ι']
      (v:PriceWindow ι κ)(w:PriceWindow ι' κ'){Y:Type} [MeasurableSpace Y]
      (ρ:Measure Y)[IsProbabilityMeasure ρ],
      PacketL2Bill (((v.kept J₁).prod (w.kept J₂)).prod ρ) (((v.law J₁).prod (w.law J₂)).prod ρ)
        ((P₁ (v.accept J₁)*P₂ (w.accept J₂))*C):=by
  obtain ⟨K₁,h₁,H₁⟩:=single_price_window law₁
  obtain ⟨K₂,h₂,H₂⟩:=single_price_window law₂
  refine ⟨K₁*K₂,ENNReal.mul_ne_top h₁ h₂,?_⟩
  intro ι κ ι' κ' _ _ v w Y _ ρ _
  let _ : IsFiniteMeasure (w.kept J₂):=by unfold PriceWindow.kept;infer_instance
  let _ : IsFiniteMeasure (w.law J₂):=by unfold PriceWindow.law;infer_instance
  have B:=packet_bill_randomizer (ρ:=ρ) (packet_bill_tensor (H₁ v) (H₂ w))
  convert B using 1; ac_rfl
end KiwiLean.R007.Gaussian
