import KiwiLean.R007.LocalPaddedDecoder
/-! Restoring the two true geometric wings uses two *independent* uniform
draws. The resulting integer arrays have the original product law, not
just the correct individual geometric marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem packet_reshuffle {S Y:Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (G:Measure S)(U:Measure Y)[SFinite G][SFinite U]:
    MeasurePreserving (fun z:(S×S)×(Y×Y)=>((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((G.prod G).prod (U.prod U)) ((G.prod U).prod (G.prod U)):=by
  have swap:MeasurePreserving Prod.swap (G.prod U) (U.prod G):=Measure.measurePreserving_swap
  have mid:MeasurePreserving (fun x:S×Y×Y=>(x.2.1,(x.1,x.2.2)))
      (G.prod (U.prod U)) (U.prod (G.prod U)):=
    (measurePreserving_prodAssoc U G U).comp
      ((swap.prod (MeasurePreserving.id U)).comp (measurePreserving_prodAssoc G U U).symm)
  exact (measurePreserving_prodAssoc G U (G.prod U)).symm.comp
    (((MeasurePreserving.id G).prod mid).comp (measurePreserving_prodAssoc G G (U.prod U)))

theorem two_draws_preserve {S Y E Ω:Type*} [MeasurableSpace S][MeasurableSpace Y]
    [MeasurableSpace E][MeasurableSpace Ω] {G:Measure S}{U:Measure Y}{H:Measure E}
    [SFinite G][SFinite U][SFinite H]{μ:Measure Ω}[SFinite μ]
    {w:Ω→S×S}(W:MeasurePreserving w μ (G.prod G)) {f:S×Y→E}
    (F:MeasurePreserving f (G.prod U) H):
    MeasurePreserving (fun z:Ω×(Y×Y)=>(f ((w z.1).1,z.2.1),f ((w z.1).2,z.2.2)))
      (μ.prod (U.prod U)) (H.prod H):=
  (F.prod F).comp ((packet_reshuffle G U).comp (W.prod (MeasurePreserving.id (U.prod U))))
#print axioms two_draws_preserve
end KiwiLean.R007.BlockApprox
