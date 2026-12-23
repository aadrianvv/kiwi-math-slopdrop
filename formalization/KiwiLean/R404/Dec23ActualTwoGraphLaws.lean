import KiwiLean.R404.Dec23SignedPairGraphJoin
import KiwiLean.R404.Dec23FixedSignedDataset
/-! Marginal measurements that suffice for one fixed signed stencil.
Both samples are recorded on the original common thresholds. The signed
and critical marginal graph theorems are separate, and need not be
asserted jointly or independent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
open Set Filter Real MeasureTheory
open scoped ENNReal Classical Topology
variable {X Y:Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]

private theorem two_maps_join {A B Z:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace Z]
    (μ:ProbabilityMeasure A)(f:A→B)(g:B→Z)(mf:Measurable f)(mg:Measurable g):
    (μ.map f).map g=μ.map (fun x=>g (f x)):=Subtype.ext (Measure.map_map mg mf)

set_option synthInstance.maxSize 1024 in
theorem joint_ordinary_read (S:SignedAreaStencil){e:ℝ}{R:ℕ→ℝ}{p:ℕ→Icc (0:ℝ) 1}
    (criticalState:ℕ→ArmLabels→X)(tiltedState:ℕ→ArmLabels→Y)(mx:∀n,Measurable (criticalState n))
    (my:∀n,Measurable (tiltedState n))(Q:ProbabilityMeasure (X×Y))
    (W:X→(S.V→ℝ)×(S.V→ℝ))(B:Y→S.edges→Bool)(mw:Measurable W)(mb:Measurable B)
    (joint:Tendsto (fun n=>physicalLabels.map (fun v=>(criticalState n v,tiltedState n v))) atTop (𝓝 Q))
    (old:Tendsto (fun n=>physicalLabels.map (fun v=>(criticalState n v,(S.observe e (R n) (p n) v).2))) atTop
      (𝓝 (Q.map (fun q=>(q.1,W q.1)))))
    (bits:Tendsto (fun n=>physicalLabels.map (fun v=>(tiltedState n v,(S.observe e (R n) (p n) v).1))) atTop
      (𝓝 (Q.map (fun q=>(q.2,B q.2))))):
    Tendsto (fun n=>S.law e (R n) (p n)) atTop (𝓝 (Q.map (fun q=>(B q.2,W q.1)))):=by
  let d:=fun n=>S.observe e (R n) (p n)
  let f:=fun (n:ℕ) (v:ArmLabels)=>(((criticalState n v,tiltedState n v),(d n v).2),(d n v).1)
  have mf (n:ℕ):Measurable (f n):=(((mx n).prodMk (my n)).prodMk
    (S.measure_observe e (R n) (p n)).snd).prodMk (S.measure_observe e (R n) (p n)).fst
  let P:=fun n=>physicalLabels.map (f n)
  have H:=GPSUnmarked.pair_and_critical_weights P Q W B mw mb
    (joint.congr (fun n=>(two_maps_join physicalLabels (f n) _ (mf n) (measurable_fst.comp measurable_fst)).symm))
    (old.congr (fun n=>(two_maps_join physicalLabels (f n) _ (mf n)
       ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))).symm))
    (bits.congr (fun n=>(two_maps_join physicalLabels (f n) _ (mf n)
       ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).symm))
  exact H.congr (fun n=>two_maps_join physicalLabels (f n) _ (mf n) (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

#print axioms joint_ordinary_read
end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
