import KiwiLean.R404.RingPacketSecondMoment
/-! # Same-sample simultaneous packet prices, even when the two counts are dependent
Each packet contributes if both opposite contacts occur. We integrate an
exact samplewise inequality, not a product of the two cluster laws. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory
open scoped BigOperators Classical
theorem packet_sum_le_four {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ:Measure Ω) [IsFiniteMeasure μ] (A:ι→Set Ω) (meas:∀i,MeasurableSet (A i))
    (X Y:Ω→ℕ) (M:ℕ) (xm:∀w,X w≤M) (ym:∀w,Y w≤M)
    (xt:∀k:ℕ,μ.real {w|k≤X w}≤(1/4:ℝ)^k) (yt:∀k:ℕ,μ.real {w|k≤Y w}≤(1/4:ℝ)^k)
    (dom:∀w,(Finset.univ.filter (fun i=>w∈A i)).card≤2*X w*Y w):
    ∑i,μ.real (A i)≤4:=by
  obtain ⟨f,fi,fl,fx⟩:=geometric_square_majorant μ X M xm xt
  obtain ⟨g,gi,gl,gy⟩:=geometric_square_majorant μ Y M ym yt
  let z:=fun i w=>(A i).indicator (fun _=>(1:ℝ)) w
  have zi (i:ι):Integrable (z i) μ:=(integrable_const _).indicator (meas i)
  have pay (i:ι): (∫w,z i w ∂μ)=μ.real (A i):=integral_indicator_one (meas i)
  have bound (w:Ω):∑i,z i w≤f w+g w:=by
    have card:(∑i,z i w)=((Finset.univ.filter fun i=>w∈A i).card:ℝ):=by
      simp only [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases yes:w∈A i <;> simp [z,yes]
    have ct:((Finset.univ.filter fun i=>w∈A i).card:ℝ)≤2*(X w:ℝ)*(Y w:ℝ):=by exact_mod_cast dom w
    rw [card]
    exact ct.trans (by nlinarith only [sq_nonneg ((X w:ℝ)-(Y w:ℝ)),fx w,gy w])
  have step:=integral_mono (integrable_finsetSum _ (fun i _=>zi i)) (fi.add gi) bound
  change (∫w,∑i,z i w ∂μ)≤∫w,f w+g w ∂μ at step
  rw [integral_finsetSum _ (fun i _=>zi i),integral_add fi gi] at step
  simpa only [pay] using step.trans (show (∫w,f w ∂μ)+(∫w,g w ∂μ)≤4 by linarith only [fl,gl])
#print axioms packet_sum_le_four
end KiwiLean.R404.RingTransfer
