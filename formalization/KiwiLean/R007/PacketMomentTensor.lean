import KiwiLean.R007.LocalMomentAuxiliary
/-! An actual two-partition comparison conditions on *both* independent
difference sheets. Tensorizing the marginal relative L² bills preserves
the L² exponent, rather than losing a second square root. Shared measurable
decoding need not factor across the two sheets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal

def PacketL2Bill {S:Type*} [MeasurableSpace S] (ν μ:Measure S) (K:ℝ≥0∞):Prop:=
  ∀F:S→ℝ≥0∞,Measurable F→(∫⁻x,F x ∂ν)≤K*((∫⁻x,F x^(2:ℝ) ∂μ)^(1/(2:ℝ)))

theorem packet_bill_tensor {S T:Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν₁ μ₁:Measure S}{ν₂ μ₂:Measure T}[SFinite ν₂][SFinite μ₂]{K₁ K₂:ℝ≥0∞}
    (h₁:PacketL2Bill ν₁ μ₁ K₁)(h₂:PacketL2Bill ν₂ μ₂ K₂):
    PacketL2Bill (ν₁.prod ν₂) (μ₁.prod μ₂) (K₁*K₂):=by
  intro F mF
  let g:=fun x:S=>∫⁻y,F (x,y)^(2:ℝ) ∂μ₂
  have mg:Measurable g:=(mF.pow_const (2:ℝ)).lintegral_prod_right'
  have mr:Measurable (fun x=>(g x)^(1/(2:ℝ))):=mg.pow_const _
  have sq:(fun x=>(g x^(1/(2:ℝ)))^(2:ℝ))=g:=by
    funext x;rw [←ENNReal.rpow_mul];norm_num
  have h:=h₁ (fun x=>(g x)^(1/(2:ℝ))) mr
  rw [sq] at h
  calc
    _ = ∫⁻x,∫⁻y,F (x,y) ∂ν₂ ∂ν₁:=lintegral_prod _ mF.aemeasurable
    _ ≤ ∫⁻x,K₂*(g x)^(1/(2:ℝ)) ∂ν₁:=lintegral_mono fun x=>
      h₂ (fun y=>F (x,y)) (mF.comp measurable_prodMk_left)
    _ = K₂ * ∫⁻x,(g x)^(1/(2:ℝ)) ∂ν₁:=lintegral_const_mul _ mr
    _ ≤ K₂*(K₁*(∫⁻x,g x ∂μ₁)^(1/(2:ℝ))):=mul_le_mul_right h _
    _ = (K₁*K₂)*((∫⁻z,F z^(2:ℝ) ∂μ₁.prod μ₂)^(1/(2:ℝ))):=by
      rw [lintegral_prod _ (mF.pow_const (2:ℝ)).aemeasurable];ac_rfl

theorem packet_bill_randomizer {S Y:Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {ν μ:Measure S}{ρ:Measure Y}[IsProbabilityMeasure ρ]{K:ℝ≥0∞}
    (h:PacketL2Bill ν μ K):PacketL2Bill (ν.prod ρ) (μ.prod ρ) K:=
  fun F hm=>local_moment_auxiliary h F hm

#print axioms packet_bill_tensor
#print axioms packet_bill_randomizer
end KiwiLean.R007.Gaussian
