import KiwiLean.R404.Dec23ArmPriceReads
import Mathlib.Probability.Independence.InfinitePi
/-! Genuine finite-site absolute comparison between a quotient lattice
and the infinite product field. Charts may cross a chosen fundamental
cell wall, and even have holes, provided their read set injects. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory ProbabilityTheory Pivotal
open scoped ENNReal Classical

def quotientBits (Γ:Type*) (p:Icc (0:ℝ) 1):Measure (Γ→Bool):=
  Measure.infinitePi (fun _ : Γ=>bernoulliMeasure true false p)

instance quotientProbability (Γ:Type*) (p:Icc (0:ℝ) 1):IsProbabilityMeasure (quotientBits Γ p):=by
  unfold quotientBits
  infer_instance

theorem chart_read {Γ:Type*} (π:Site→Γ) (U:Set Site) (inj:Set.InjOn π U) (p:Icc (0:ℝ) 1):
    MeasurePreserving (fun w:Γ→Bool=>readColors U (w ∘ π)) (quotientBits Γ p) (colorsOnLaw U p):=by
  refine ⟨Measurable.of_eval (fun x=>measurable_pi_apply (π x.val)),?_⟩
  apply Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Γ=>bernoulliMeasure true false p) (f:=fun i:U=>π i.val)
  intro x y h
  exact Subtype.ext (inj x.property y.property h)

theorem chart_probability {Γ:Type*} (π:Site→Γ) {U:Set Site} (fin:U.Finite) (inj:Set.InjOn π U)
    {E:Set Config} (read:ReadsSites U E) (p:Icc (0:ℝ) 1):
    (quotientBits Γ p).real {w|w ∘ π∈E}=(siteLaw p).real E:=by
  let _:Finite U:=fin.to_subtype
  let S:Set (U→Bool):={b|fillBits U b∈E}
  have ord:=measurePreserving_readColors U p
  have quot:=chart_read π U inj p
  have ms:MeasurableSet S:=(Set.to_countable _).measurableSet
  have same:{w:Γ→Bool|w ∘ π∈E}=(fun w:Γ→Bool=>readColors U (w ∘ π)) ⁻¹' S:=by
    ext w
    exact read (w ∘ π) (fillBits U (readColors U (w ∘ π))) (fun x hx=>by simp [fillBits,hx,readColors])
  rw [same,quot.measureReal_preimage ms.nullMeasurableSet,read.preimage,ord.measureReal_preimage ms.nullMeasurableSet]

theorem chart_pair {Γ:Type*} (π:Site→Γ) {U V:Set Site} (u:U.Finite) (v:V.Finite)
    (inj:Set.InjOn π (U∪V)) (off:Disjoint U V) {E F:Set Config} (e:ReadsSites U E) (f:ReadsSites V F) (p:Icc (0:ℝ) 1):
    (quotientBits Γ p).real {w|w ∘ π∈E∩F}=(siteLaw p).real E*(siteLaw p).real F:=
  (chart_probability π (u.union v) inj (e.inter f) p).trans (measureReal_inter_of_reads p u v off e f)

#print axioms chart_probability
#print axioms chart_pair
end KiwiLean.R404.Triangular.PeriodicPlateau