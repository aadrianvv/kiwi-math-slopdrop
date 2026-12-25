import KiwiLean.R033.SechUnitPrice
/-! Identical joint covariance data give the same countably monitored
orthant probability, including singular degenerate grids. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory
theorem same_countable_gram {Ω Υ ι:Type}[MeasurableSpace Ω][MeasurableSpace Υ][Countable ι]
    {P:Measure Ω}[IsProbabilityMeasure P]{Q:Measure Υ}[IsProbabilityMeasure Q]
    {X:ι→Ω→ℝ}{Y:ι→Υ→ℝ}(gx:IsGaussianProcess X P)(gy:IsGaussianProcess Y Q)
    (mx:∀i,Measurable (X i))(my:∀i,Measurable (Y i))
    (cx:∀i,(∫z,X i z ∂P)=0)(cy:∀i,(∫z,Y i z ∂Q)=0)
    (G:∀i j,cov[X i,X j;P]=cov[Y i,Y j;Q])(c:ι→ℝ):
    P.real {z|∀i,X i z≤c i}=Q.real {z|∀i,Y i z≤c i}:=by
  let V:=fun i j:ι=>cov[Y i,Y j;Q]
  have finite(s:Finset ι):Orthant (fun z (i:s)=>X i z) P (fun i:s=>c i)=
      Orthant (fun z (i:s)=>Y i z) Q (fun i:s=>c i):=by
    let t:↥s→ι:=Subtype.val
    have a:=centered_grid (K:=V) gx cx G t
    have b:=centered_grid (K:=V) gy cy (fun _ _=>rfl) t
    rw [orthant_law (gaussian_grid gx t).aemeasurable,orthant_law (gaussian_grid gy t).aemeasurable]
    exact le_antisymm (slepian_barrier a b (fun _=>rfl) (fun _ _=>le_rfl) _)
      (slepian_barrier b a (fun _=>rfl) (fun _ _=>le_rfl) _)
  have A:=finite_test_limit (μ:=P) mx c
  simp_rw [finite] at A
  exact tendsto_nhds_unique A (finite_test_limit (μ:=Q) my c)
#print axioms same_countable_gram
end KiwiLean.R033
