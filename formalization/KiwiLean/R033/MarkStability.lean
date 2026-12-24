import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
/-! Passage from weak endpoint convergence to genuinely measurable
coefficient marks, including indicator tests for atoms, jointly with a
bounded observation of the opposite end. Only a fixed dominating measure
for the *first marginal* is needed; no continuity of a sampling kernel
or pointwise convergence of conditional densities is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology BoundedContinuousFunction

def markedAverage {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P:Measure (X×Y))(g:X→ℝ)(h:Y→ℝ):ℝ:=∫z,g z.1*h z.2 ∂P

theorem marked_average_cost {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P:Measure (X×Y))(R:Measure X)(dom:P.map Prod.fst≤R)
    {g f:X→ℝ}(mg:Measurable g)(mf:Measurable f)(ig:Integrable g R)(iff':Integrable f R)
    {h:Y→ℝ}(mh:Measurable h)(b:∀y,|h y|≤1):
    |markedAverage P g h - markedAverage P f h| ≤∫x,|g x-f x| ∂R:=by
  have int(k:X→ℝ)(mk:Measurable k)(ik:Integrable k R):Integrable (fun z:X×Y=>k z.1) P:=
    (integrable_map_measure mk.aestronglyMeasurable measurable_fst.aemeasurable).1 (ik.mono_measure dom)
  have bd:∀ᵐ z:X×Y ∂P,‖h z.2‖≤1:=ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using b z.2)
  have prodI(k:X→ℝ)(mk:Measurable k)(ik:Integrable k R):Integrable (fun z:X×Y=>k z.1*h z.2) P:=
    (int k mk ik).mul_bdd (mh.comp measurable_snd).aestronglyMeasurable bd
  let d:=fun x=>g x-f x
  have D:Integrable d R:=ig.sub iff'
  have md:Measurable d:=mg.sub mf
  have eq:markedAverage P g h-markedAverage P f h=∫z,d z.1*h z.2 ∂P:=by
    unfold markedAverage
    rw [←integral_sub (prodI g mg ig) (prodI f mf iff')]
    exact integral_congr_ae (ae_of_all _ (fun z=>by dsimp only [d];ring))
  rw [eq]
  calc _ ≤ ∫z,|d z.1*h z.2| ∂P:=abs_integral_le_integral_abs
       _ ≤ ∫z,|d z.1| ∂P:=by
          apply integral_mono (prodI _ md D).abs (int _ (continuous_abs.measurable.comp md) D.abs)
          intro z;change |d z.1*h z.2|≤|d z.1|;rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (b z.2)
       _ = ∫x,|d x| ∂P.map Prod.fst:=(integral_map measurable_fst.aemeasurable (continuous_abs.measurable.comp md).aestronglyMeasurable).symm
       _ ≤ _ :=integral_mono_measure dom (ae_of_all _ (fun _=>abs_nonneg _)) D.abs

theorem measurable_endpoint_marks {X Y:Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {R:Measure X} [R.WeaklyRegular] (P:ℕ→Measure (X×Y)) (Q:Measure (X×Y))
    (bounds:∀n,(P n).map Prod.fst≤R)(boundQ:Q.map Prod.fst≤R)
    {h:Y→ℝ}(mh:Measurable h)(b:∀y,|h y|≤1)
    (weak:∀u:X→ᵇℝ,Tendsto (fun n=>markedAverage (P n) u h) atTop (𝓝 (markedAverage Q u h)))
    {g:X→ℝ}(mg:Measurable g)(ig:Integrable g R):
    Tendsto (fun n=>markedAverage (P n) g h) atTop (𝓝 (markedAverage Q g h)):=by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε ep
  have e:0<ε/4:=by positivity
  obtain ⟨u,price,ui⟩:=ig.exists_boundedContinuous_integral_sub_le e
  simp only [Real.norm_eq_abs] at price
  have B:=marked_average_cost Q R boundQ mg u.continuous.measurable ig ui mh b
  filter_upwards [Metric.tendsto_nhds.mp (weak u) (ε/4) e] with n hn
  have A:=marked_average_cost (P n) R (bounds n) mg u.continuous.measurable ig ui mh b
  simp only [Real.dist_eq] at hn ⊢
  obtain ⟨al,ar⟩:=abs_le.mp (A.trans price)
  obtain ⟨bl,br⟩:=abs_le.mp (B.trans price)
  obtain ⟨cl,cr⟩:=abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
#print axioms measurable_endpoint_marks
end KiwiLean.R033
