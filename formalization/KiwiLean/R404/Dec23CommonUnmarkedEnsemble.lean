import KiwiLean.R404.Dec23PhysicalEnsembleLaw

/-! The limiting *geometric* reference collection is shared across lattice
paths; each path may have its own coupling. Equality of scalar output laws
across paths is deduced rather than included in the cluster hypotheses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace UnmarkedArea
open scoped ENNReal NNReal Topology Classical BigOperators

variable {Y Ω Ξ:Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {C:Y→NonemptyCompacts (ℝ×ℝ)} {z:Y→ℝ×ℝ} {w b A:Y→ℝ}
variable {lo hi:ℕ→ℝ≥0} {l h:ℝ≥0}

structure ReferenceAreaCollection (Y:Type*) where
  count : ℕ
  position : Fin count→Y
  areas : Fin count→FiniteMeasure (ℝ×ℝ)

def ReferenceAreaCollection.occupation (T:ReferenceAreaCollection Y) (C:Y→NonemptyCompacts (ℝ×ℝ)) (z:Y→ℝ×ℝ) (w b A:Y→ℝ)
    (l h:ℝ≥0) (k:ℝ):ℝ:= k*∑i:Fin T.count,
  ((if l≤(T.areas i).mass ∧ (T.areas i).mass<h then
    (T.areas i) (hardSpatialWindow C z w b A (T.position i)) else (0:ℝ≥0)):ℝ)

structure MatchesReferenceCollection (T:ReferenceAreaCollection Y) (center:Site) (size t m:ℕ→ℕ) (cfg:ℕ→Config) where
  parts : Fin T.count→MatchedPart C z w b A lo hi l h
  matching : ∀ᶠ i:ℕ in atTop,∃e:Fin T.count ≃ ↥(visibleSet (cfg i) center (t i) (m i)),
      ∀k,IsTrueAreaPart (parts k) i (volumeRadius (size i)) center (size i) (t i) (m i) (e k)
  exact_position : ∀i,(parts i).target=T.position i
  exact_measure : ∀i,(parts i).area=T.areas i

theorem MatchesReferenceCollection.toPhysical {T:ReferenceAreaCollection Y} {center:Site} {size t m:ℕ→ℕ} {cfg:ℕ→Config}
    (P:MatchesReferenceCollection (C:=C) (z:=z) (w:=w) (b:=b) (A:=A) (lo:=lo) (hi:=hi) (l:=l) (h:=h)
      T center size t m cfg) (k:ℝ):
    PhysicalEnsembleMatch (C:=C) (z:=z) (w:=w) (b:=b) (A:=A) (lo:=lo) (hi:=hi) (l:=l) (h:=h)
      center size t m cfg k (T.occupation C z w b A l h k):=by
  refine ⟨T.count,P.parts,P.matching,?_⟩
  unfold ReferenceAreaCollection.occupation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [MatchedPart.limitMass,P.exact_position,P.exact_measure]

/-- Every coupled sample matches literal lattice supports and counting
measures to the reference ones. No common limit of rooted finite measures,
test probabilities, or cell-averaged expectations is part of the data. -/
theorem trimmed_area_law_of_common_ensemble (ν:ProbabilityMeasure Ξ) (ref:Ξ→ReferenceAreaCollection Y)
    (μ:ProbabilityMeasure Ω) (cfg:ℕ→Ω→Config) (limCfg:Ω→Ξ) (limLaw:MeasurePreserving limCfg (μ:Measure Ω) ν)
    (p:ℕ→Icc (0:ℝ) 1) (law:∀i,MeasurePreserving (cfg i) (μ:Measure Ω) (siteLaw (p i)))
    (center:Site) (size t m u v:ℕ→ℕ) (ap:∀ᶠ i:ℕ in atTop,0<size i ∧ size i≤u i ∧ v i≤2*size i)
    (hl:Tendsto lo atTop (𝓝 l)) (hh:Tendsto hi atTop (𝓝 h))
    (lower:∀i,lo i=(u i:ℝ≥0)*(size i:ℝ≥0)⁻¹) (upper:∀i,hi i=(v i:ℝ≥0)*(size i:ℝ≥0)⁻¹)
    (hc:Continuous C) (hz:Continuous z) (hw:Continuous w) (hb:Continuous b) (hA:Continuous A)
    {k:ℝ} (nm:Tendsto (fun i=>(volumeRadius (size i))^2/((reservoirCore center (t i)).card:ℝ)) atTop (𝓝 k))
    (observable:Measurable (fun ξ=>(ref ξ).occupation C z w b A l h k))
    (matches:∀ᵐ ω ∂(μ:Measure Ω),Nonempty (MatchesReferenceCollection (C:=C) (z:=z) (w:=w) (b:=b) (A:=A)
      (lo:=lo) (hi:=hi) (l:=l) (h:=h) (ref (limCfg ω)) center size t m (fun i=>cfg i ω))):
    Tendsto (fun i=>trimmedAreaLaw (p i) center (size i) (m i) (t i) (u i) (v i)) atTop
      (𝓝 (ν.map (fun ξ=>(ref ξ).occupation C z w b A l h k))):=by
  let g:=fun ξ=>(ref ξ).occupation C z w b A l h k
  have E:μ.map (g ∘ limCfg)=ν.map g:=by
    apply Subtype.ext
    change Measure.map (g ∘ limCfg) (μ:Measure Ω)=Measure.map g (ν:Measure Ξ)
    rw [←Measure.map_map observable limLaw.measurable,limLaw.map_eq]
  rw [←E]
  exact trimmed_area_law_of_physical_match μ cfg p law _ (observable.comp limLaw.measurable).aemeasurable
    center size t m u v ap hl hh lower upper hc hz hw hb hA nm
    (matches.mono (fun _ ⟨M⟩=>⟨M.toPhysical k⟩))

#print axioms MatchesReferenceCollection.toPhysical
#print axioms trimmed_area_law_of_common_ensemble
end KiwiLean.R404.Triangular.RecordCross
end
