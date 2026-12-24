import KiwiLean.R404.Dec24ShapeNaturalProfilePackage
import Mathlib.Topology.Sequences
/-! Relative, not merely absolute, equivalence of the conditional mean
and RMS gyration profiles, simultaneously and uniformly on every compact
set of the raw bias. Both ratios use the continuum profile evaluated
at the *moving* raw bias and the actual single-size conditional law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
def gyrationMean (P:ProbabilityMeasure ShapeSpace):ℝ:=∫μ,shapeGyration μ ∂(P:Measure ShapeSpace)
def gyrationRms (P:ProbabilityMeasure ShapeSpace):ℝ:=Real.sqrt (∫μ,(shapeGyration μ)^2 ∂(P:Measure ShapeSpace))
def rawNaturalBias (n:ℕ)(p:Set.Icc (0:ℝ) 1):ℝ:=((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)
def relativeGyrations (Q:ℝ→ProbabilityMeasure ShapeSpace)(n:ℕ)(p:Set.Icc (0:ℝ) 1)
    (pos:0<fullVolumeMass p n):ℝ×ℝ:=
  let P:=exactShapeWeakLaw p n (shapeNaturalScale n) pos
  let G:=Q (rawNaturalBias n p)
  (gyrationMean P/gyrationMean G,gyrationRms P/gyrationRms G)
theorem relative_gyrations_of_moving {Q:ℝ→ProbabilityMeasure ShapeSpace}(G:NaturalProfileConclusions Q)
    (z:ℝ)(n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)(hn:∀i,0<n i)
    (pos:∀i,0<fullVolumeMass (p i) (n i))(large:Tendsto n atTop atTop)
    (lim:Tendsto (fun i=>rawNaturalBias (n i) (p i)) atTop (𝓝 z)):
    Tendsto (fun i=>relativeGyrations Q (n i) (p i) (pos i)) atTop (𝓝 ((1:ℝ),(1:ℝ))):=by
  let P (i:ℕ):=exactShapeWeakLaw (p i) (n i) (shapeNaturalScale (n i)) (pos i)
  let t (i:ℕ):=rawNaturalBias (n i) (p i)
  have moments:=(G.sequential z n p hn pos large lim).2.1
  have m:Tendsto (fun i=>gyrationMean (P i)) atTop (𝓝 (gyrationMean (Q z))):=by
    simpa only [gyrationMean,Real.rpow_one] using moments 1 (by norm_num)
  have sq:Tendsto (fun i=>∫μ,(shapeGyration μ)^2 ∂(P i:Measure ShapeSpace)) atTop
      (𝓝 (∫μ,(shapeGyration μ)^2 ∂(Q z:Measure ShapeSpace))):=by
    simpa only [Real.rpow_two] using moments 2 (by norm_num)
  have s:Tendsto (fun i=>gyrationRms (P i)) atTop (𝓝 (gyrationRms (Q z))):=Real.continuous_sqrt.continuousAt.tendsto.comp sq
  have mc:Tendsto (fun i=>gyrationMean (Q (t i))) atTop (𝓝 (gyrationMean (Q z))):=G.meanContinuous.continuousAt.tendsto.comp lim
  have sc:Tendsto (fun i=>gyrationRms (Q (t i))) atTop (𝓝 (gyrationRms (Q z))):=G.rmsContinuous.continuousAt.tendsto.comp lim
  have mp:gyrationMean (Q z)≠0:=(G.proper z).2.1.ne'
  have sp:gyrationRms (Q z)≠0:=(G.proper z).2.2.ne'
  simpa only [relativeGyrations,Pi.div_apply,P,t,div_self mp,div_self sp] using (m.div mc mp).prodMk_nhds (s.div sc sp)
/-- The quantifiers here are the literal compact-window uniformity: one
threshold works simultaneously for every positive atom in each compact
set, with the two profile ratios arbitrarily close to one. -/
theorem relative_gyrations_uniform_on_compact {Q:ℝ→ProbabilityMeasure ShapeSpace}(G:NaturalProfileConclusions Q)
    {K:Set ℝ}(hk:IsCompact K){e:ℝ}(ep:0<e):
    ∃N:ℕ,∀n≥N,0<n→∀p:Set.Icc (0:ℝ) 1,rawNaturalBias n p∈K→
      ∀pos:0<fullVolumeMass p n,dist (relativeGyrations Q n p pos) ((1:ℝ),(1:ℝ))<e:=by
  by_contra no
  have fail (i:ℕ):∃n≥i,0<n ∧ ∃p:Set.Icc (0:ℝ) 1,rawNaturalBias n p∈K ∧
      ∃pos:0<fullVolumeMass p n,e≤dist (relativeGyrations Q n p pos) ((1:ℝ),(1:ℝ)):=by
    by_contra h
    apply no
    refine ⟨i,?_⟩
    intro n ni hn p hi pos
    exact lt_of_not_ge fun bad=>h ⟨n,ni,hn,p,hi,pos,bad⟩
  choose n hi hn p hmem pos bad using fail
  obtain ⟨z,_,j,ij,lim⟩:=hk.tendsto_subseq hmem
  have grow:Tendsto (n ∘ j) atTop atTop:=(tendsto_atTop_mono hi tendsto_id).comp ij.tendsto_atTop
  have V:=relative_gyrations_of_moving G z (n∘j) (p∘j) (fun i=>hn (j i)) (fun i=>pos (j i)) grow lim
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp V e ep
  exact (not_lt_of_ge (bad (j N))) (hN N le_rfl)
#print axioms relative_gyrations_uniform_on_compact
end KiwiLean.R404.Triangular.Shape
