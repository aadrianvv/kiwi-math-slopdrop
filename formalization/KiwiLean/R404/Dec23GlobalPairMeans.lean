import KiwiLean.R404.Dec23PairRootMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Honest annealed estimate for the guarded root-area observable. The
fine-grid discrepancy is needed only in L¹, and it is never multiplied
by the number of cells; L² is used only for the coarse retained roots. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Classical

theorem integral_pair_root_price {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y T E D N:Ω→ℝ)(IX:Integrable X μ)(IY:Integrable Y μ)
    (IT:Integrable (fun w=>T w^2) μ)(IE:Integrable E μ)(ID:Integrable D μ)(IN':Integrable N μ)
    (En:∀w,0≤E w){k L h:ℝ}(kp:0≤k)(lp:0≤L)(hp:0<h)
    (point:∀w,|X w-Y w|≤k*D w+T w*min 1 (L*(k*E w))+L*k^2*N w):
    |(∫w,X w ∂μ)-(∫w,Y w ∂μ)|≤ k*(∫w,D w ∂μ)+h*(∫w,T w^2 ∂μ)+
       (L*k)/(4*h)*(∫w,E w ∂μ)+L*k^2*(∫w,N w ∂μ):=by
  let A:=fun w=>k*D w
  let B:=fun w=>h*(T w)^2
  let C:=fun w=>(L*k)/(4*h)*E w
  let V:=fun w=>L*k^2*N w
  have IA:Integrable A μ:=ID.const_mul _
  have IB:Integrable B μ:=IT.const_mul _
  have IC:Integrable C μ:=IE.const_mul _
  have IV:Integrable V μ:=IN'.const_mul _
  have U (w:Ω):|X w-Y w|≤((A+B+C)+V) w:=by
    have H:=young_occupied_root (T:=T w) (a:=L*k) (En w) (mul_nonneg lp kp) hp
    rw [mul_assoc L k (E w)] at H
    exact (point w).trans (by change _≤k*D w+h*T w^2+(L*k)/(4*h)*E w+L*k^2*N w;linarith only [H])
  rw [←integral_sub IX IY]
  calc _≤∫w,|X w-Y w| ∂μ:=by
         simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w=>X w-Y w)
       _≤∫w,((A+B+C)+V) w ∂μ:=integral_mono (IX.sub IY).abs (((IA.add IB).add IC).add IV) U
       _= _:=by
          rw [integral_add' ((IA.add IB).add IC) IV,integral_add' (IA.add IB) IC,integral_add' IA IB]
          simp only [A,B,C,V,integral_const_mul]

#print axioms integral_pair_root_price
end KiwiLean.R404.Triangular.RecordCross
end
