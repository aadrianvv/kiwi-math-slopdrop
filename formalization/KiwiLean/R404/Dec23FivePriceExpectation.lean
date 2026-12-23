import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Read one signed scalar probe with a finite linear combination of five
integrable physical costs. No independence or second-moment bound for
the observed disk-pair proxy is implicit in this integration step. -/
noncomputable section
namespace KiwiLean.R404
open MeasureTheory
theorem expectation_five_prices {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y E F G H J:Ω→ℝ)(a b c d e:ℝ)
    (ix:Integrable X μ)(iy:Integrable Y μ)(ie:Integrable E μ)(iF:Integrable F μ)
    (ig:Integrable G μ)(ih:Integrable H μ)(ij:Integrable J μ)
    (cost:∀w,|X w-Y w|≤a*E w+b*F w+c*G w+d*H w+e*J w):
    |(∫w,X w ∂μ)-(∫w,Y w ∂μ)|≤a*(∫w,E w ∂μ)+b*(∫w,F w ∂μ)+c*(∫w,G w ∂μ)+d*(∫w,H w ∂μ)+e*(∫w,J w ∂μ):=by
  let s:=fun w=>a*E w+b*F w+c*G w+d*H w+e*J w
  have i₁:Integrable (fun w=>a*E w+b*F w) μ:=(ie.const_mul a).add (iF.const_mul b)
  have i₂:Integrable (fun w=>a*E w+b*F w+c*G w) μ:=i₁.add (ig.const_mul c)
  have i₃:Integrable (fun w=>a*E w+b*F w+c*G w+d*H w) μ:=i₂.add (ih.const_mul d)
  have i₄:Integrable s μ:=i₃.add (ij.const_mul e)
  rw [←integral_sub ix iy]
  calc _≤∫w,|X w-Y w| ∂μ:=by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w=>X w-Y w)
       _≤∫w,s w ∂μ:=integral_mono (ix.sub iy).abs i₄ cost
       _=_:=by
          dsimp only [s]
          rw [integral_add i₃ (ij.const_mul e),integral_add i₂ (ih.const_mul d),integral_add i₁ (ig.const_mul c),
            integral_add (ie.const_mul a) (iF.const_mul b)]
          simp only [integral_const_mul]
#print axioms expectation_five_prices
end KiwiLean.R404
end
