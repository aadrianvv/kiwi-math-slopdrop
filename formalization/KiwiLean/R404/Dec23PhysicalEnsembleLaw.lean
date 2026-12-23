import KiwiLean.R404.Dec23PhysicalAreaMatching

/-! Marginalization of the ordinary unmarked ensemble matching. Only the
original measure-valued cluster match and measurability of its scalar limit
on the coupling space are assumed. No law of a mass-band statistic or of
a rooted cluster is assumed. The finite scalar law on the left is computed
under the actual Bernoulli measure at the varying parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace UnmarkedArea
open scoped ENNReal NNReal Topology Classical BigOperators

theorem measurable_trimmedMacroMass_all (n m t u v:ℕ):MeasurableSet (trimmedMacroMass n m t u v):=by
  have pair (u v:ℕ):MeasurableSet {ω:Config|(u:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<(v:ℕ∞)}:=
    measurable_clusterVolume (Set.to_countable {x:ℕ∞|(u:ℕ∞)≤x ∧ x<(v:ℕ∞)}).measurableSet
  exact (pair u v).inter (((pair n (2*n)).inter (measurableSet_fullPlaneArm 0 m).compl).inter (measurableSet_fullPlaneArm 0 (3*t)))

variable {Y Ω:Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Ω]
variable {C:Y→NonemptyCompacts (ℝ×ℝ)} {z:Y→ℝ×ℝ} {w b A:Y→ℝ}
variable {lo hi:ℕ→ℝ≥0} {l h:ℝ≥0}

/-- For each coupled sample there are finitely many continuum clusters with
their actual limit measures and supports. The realization of the target
observable is defined from these areas, not an expectation or a probability
convergence assumption. -/
structure PhysicalEnsembleMatch (center:Site) (size t m:ℕ→ℕ)
    (ω:ℕ→Config) (norm:ℝ) (target:ℝ) where
  count : ℕ
  parts : Fin count→MatchedPart C z w b A lo hi l h
  matching : ∀ᶠ i:ℕ in atTop,∃e:Fin count ≃ ↥(visibleSet (ω i) center (t i) (m i)),
      ∀k,IsTrueAreaPart (parts k) i (volumeRadius (size i)) center (size i) (t i) (m i) (e k)
  target_value : target=norm*∑k:Fin count,((parts k).limitMass:ℝ)

theorem trimmed_area_law_of_physical_match (μ:ProbabilityMeasure Ω) (cfg:ℕ→Ω→Config)
    (p:ℕ→Icc (0:ℝ) 1) (law:∀i,MeasurePreserving (cfg i) (μ:Measure Ω) (siteLaw (p i)))
    (f:Ω→ℝ) (mf:AEMeasurable f (μ:Measure Ω))
    (center:Site) (size t m u v:ℕ→ℕ) (ap:∀ᶠ i:ℕ in atTop,0<size i ∧ size i≤u i ∧ v i≤2*size i)
    (hl:Tendsto lo atTop (𝓝 l)) (hh:Tendsto hi atTop (𝓝 h))
    (lower:∀i,lo i=(u i:ℝ≥0)*(size i:ℝ≥0)⁻¹) (upper:∀i,hi i=(v i:ℝ≥0)*(size i:ℝ≥0)⁻¹)
    (hc:Continuous C) (hz:Continuous z) (hw:Continuous w) (hb:Continuous b) (hA:Continuous A)
    {k:ℝ} (nm:Tendsto (fun i=>(volumeRadius (size i))^2/((reservoirCore center (t i)).card:ℝ)) atTop (𝓝 k))
    (matches:∀ᵐ ω ∂(μ:Measure Ω),Nonempty (PhysicalEnsembleMatch (C:=C) (z:=z) (w:=w) (b:=b) (A:=A)
      (lo:=lo) (hi:=hi) (l:=l) (h:=h) center size t m (fun i=>cfg i ω) k (f ω))):
    Tendsto (fun i=>trimmedAreaLaw (p i) center (size i) (m i) (t i) (u i) (v i)) atTop (𝓝 (μ.map f)):=by
  let g:=fun i=>cellAverage ((size i:ℝ)^(5/91:ℝ)) (reservoirCore center (t i))
    (trimmedMacroMass (size i) (m i) (t i) (u i) (v i))
  have gm (i:ℕ):Measurable (g i):=cellAverage_measurable _ _ (measurable_trimmedMacroMass_all ..)
  have conv:=matched_occupations_weak μ (fun i=>(g i) ∘ cfg i) f
    (fun i=>((gm i).comp (law i).measurable).aemeasurable) mf hc hz hw hb hA hl hh nm (by
      filter_upwards [matches] with ω ⟨H⟩
      rw [H.target_value]
      exact ⟨match_visible_occupations center size t m u v _ ap lower upper H.count H.parts H.matching k⟩)
  apply conv.congr
  intro i
  apply Subtype.ext
  change Measure.map ((g i) ∘ cfg i) (μ:Measure Ω)=Measure.map (g i) (siteLaw (p i))
  rw [←Measure.map_map (gm i) (law i).measurable,(law i).map_eq]

#print axioms trimmed_area_law_of_physical_match
end KiwiLean.R404.Triangular.RecordCross
end
