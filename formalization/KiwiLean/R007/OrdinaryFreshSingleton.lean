import KiwiLean.R007.OrdinaryGenericFreshSingleton
import KiwiLean.R007.FixedSeedGibbsSampler
/-! Genuine fresh exponential singleton on the already-chosen original
experiment. The independent randomizer is not adjoined after retaining
a wall. The other coordinates may already be strongly dependent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_fresh_singleton {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀ {ι B:Type}[Countable ι][Fintype B]
    {T:ℝ}(t k:ι→ℝ)(_T1:1≤T)(_finish:log 2≤T)(_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i)
    (b:B)(e:Bool)(p:ℕ)(_pp:0<p),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let cells:=fun (x:Ω)(i:Fin 1)=>J (logDyadicLoad 1 i.val (fun _=>1)) x
    let f:=fun z:X=>(freshExpVector 1 (wingSide e (z.2 b)) 0,
        wingSide e (realWingChannels (fun _:Fin 1=>0) ((cells z.1.1.1,cells z.1.1.2),cells z.1.2)) 0)
    let H:=unitExp.prod (gaussianReal 0 (windowVars (fun _=>1) (fun _=>zero_lt_one) 0))
    (∀ᵐz ∂Q,∀a:ℝ,∀h:0<a,a≤1→abs (a*centeredGeo (expSuccess a h) (rounded a (f z).1)-(f z).2)
       ≤freshCellBudget (f z)) ∧ ∀x:ℝ,0<x→Q.real {z|x≤freshCellBudget (f z)}≤
       P.real A*C*sqrt ((∫w,freshCellBudget w^p ∂H)/x^p):=by
  let fresh:=fun u:unitInterval=>freshExpVector 1 u 0
  have H:MeasurePreserving fresh volume unitExp:=
    (measurePreserving_eval (fun _:Fin 1=>unitExp) 0).comp (fresh_exp_vector_law 1)
  exact fresh_singleton_from_independent_letter law fresh H
#print axioms realised_fresh_singleton
end KiwiLean.R007.BlockApprox

