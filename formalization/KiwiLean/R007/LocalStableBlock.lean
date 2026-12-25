import KiwiLean.R007.LocalUniformSampler
import KiwiLean.R007.StableWhiteBudget
/-! A single Borel map of the local sheet and one fresh uniform
permanently fixes a whole exponential block. All future temperatures
reuse that *same* vector. The original approximation witness and its
entire joint law, not just its individual marginals, are preserved. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem permanent_seed {W:Type} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {d:ℕ}(h:Fin d→ℝ)(hp:∀i,0<h i)(μ:Measure W)[IsProbabilityMeasure μ]
    (x:W→Fin d→ℕ)(v:W→Fin d→ℝ)(mv:Measurable v)
    (X:MeasurePreserving x μ (blockLaw (fun i=>expSuccess (h i) (hp i)))):
    ∃sample:(Fin d→ℝ)→unitInterval→W×(Fin d→ℝ),Measurable (Function.uncurry sample) ∧
     ∀{Ω:Type}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
       (g:Ω→Fin d→ℝ)(_G:MeasurePreserving g P (μ.map v)),
       let Q:=P.prod (volume:Measure unitInterval)
       let out:=fun z:Ω×unitInterval=>sample (g z.1) z.2
       MeasurePreserving (fun z=>(out z).1) Q μ ∧ MeasurePreserving (fun z=>(out z).2) Q (expNoise d) ∧
       (∀ᵐz ∂Q,v (out z).1=g z.1 ∧ ∀i,rounded (h i) ((out z).2 i)=x (out z).1 i) ∧
       ∀(a:Fin d→ℝ)(ap:∀i,0<a i),MeasurePreserving (fun z i=>rounded (a i) ((out z).2 i))
         Q (blockLaw (fun i=>expSuccess (a i) (ap i))):=by
  obtain ⟨ν,pr,F,Y,same,all⟩:=lift_rounded_wing h hp x X
  let _:IsProbabilityMeasure ν:=pr
  let V:=v ∘ (Prod.fst:W×(Fin d→ℝ)→W)
  have mV:Measurable V:=mv.comp measurable_fst
  obtain ⟨sam,ms,S⟩:=sample_given_statistic ν V mV
  refine ⟨sam,ms,?_⟩
  intro Ω _ P _ g hg Q out
  have E:ν.map V=μ.map v:=by
    change ν.map (v ∘ Prod.fst)=μ.map v
    rw [←Measure.map_map mv measurable_fst,F.map_eq]
  have gg:MeasurePreserving g P (ν.map V):=by rw [E];exact hg
  obtain ⟨outLaw,outEq⟩:=S P g gg
  refine ⟨F.comp outLaw,Y.comp outLaw,?_,?_⟩
  · filter_upwards [outEq,outLaw.quasiMeasurePreserving.ae same] with z eq hs
    exact ⟨eq,hs⟩
  · intro a ap;exact (all a ap).comp outLaw
#print axioms permanent_seed
end KiwiLean.R007.BlockFourier
