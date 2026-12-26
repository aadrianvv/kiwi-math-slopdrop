import KiwiLean.R007.StatisticLift
/-! Genuine joint lift of a coupled pair of scalar statistics to two
whole input vectors, preserving both original vector laws and both
scalar statistics almost surely on the same probability space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter

theorem lift_both_real_statistics {Ω X Y:Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    (ν:Measure Ω) [IsProbabilityMeasure ν] (μ:Measure X) [IsProbabilityMeasure μ]
    (ρ:Measure Y) [IsProbabilityMeasure ρ]
    (u v:Ω→ℝ) (f:X→ℝ) (g:Y→ℝ) (hu:Measurable u) (hv:Measurable v)
    (hf:Measurable f) (hg:Measurable g) (P:ν.map u=μ.map f) (S:ν.map v=ρ.map g) :
    ∃Q:Measure ((Ω×X)×Y), IsProbabilityMeasure Q ∧
      MeasurePreserving (fun z:((Ω×X)×Y)=>z.1.1) Q ν ∧
      MeasurePreserving (fun z:((Ω×X)×Y)=>z.1.2) Q μ ∧ MeasurePreserving Prod.snd Q ρ ∧
      ∀ᵐ z ∂Q,f z.1.2=u z.1.1 ∧ g z.2=v z.1.1 := by
  obtain ⟨L,hL,pL,sL,eL⟩:=lift_equal_real_statistics ν μ u f hu hf P
  let : IsProbabilityMeasure L:=hL
  have P2 : L.map (v∘Prod.fst)=ρ.map g:=by rw [←Measure.map_map hv measurable_fst,pL.map_eq,S]
  obtain ⟨Q,hQ,pQ,sQ,eQ⟩:=lift_equal_real_statistics L ρ (v∘Prod.fst) g
    (hv.comp measurable_fst) hg P2
  refine ⟨Q,hQ,pL.comp pQ,sL.comp pQ,sQ,?_⟩
  filter_upwards [pQ.quasiMeasurePreserving.ae eL,eQ] with z h1 h2
  exact ⟨h1,h2⟩

#print axioms lift_both_real_statistics
end KiwiLean.R007.BlockFourier
