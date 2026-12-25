import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
/-! Read independent finite arrays of each of the two Brownian signs and
an extra, unused sample at the next dyadic site, from one physical world.
There is no independence hypothesis on raw coefficients versus their noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Finset

def reserveLast {X:Type*}(n:ℕ)(v:Fin (n+1)→X):(Fin n→X)×X:=
  (fun i=>v i.castSucc,v (Fin.last n))
theorem reserveLast_law {X:Type*}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ](n:ℕ):
    MeasurePreserving (reserveLast n) (Measure.pi (fun _:Fin (n+1)=>μ)) ((Measure.pi (fun _:Fin n=>μ)).prod μ):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) (Fin.last n)
  have E:reserveLast n = (Prod.swap: X×(Fin n→X)→(Fin n→X)×X) ∘ e:=by
    funext v
    change (fun i=>v i.castSucc,v (Fin.last n))=(fun i=>v ((Fin.last n).succAbove i),v (Fin.last n))
    rw [Fin.succAbove_last]
  rw [E]
  exact Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) _)

theorem paired_noise_coordinates {Y X:Type*}[MeasurableSpace Y][MeasurableSpace X]
    (W:Measure Y)[IsProbabilityMeasure W](μ:Measure X)[IsProbabilityMeasure μ]
    (e:ℕ→Y→X×X)(ind:iIndepFun e W)(noise:∀i,MeasurePreserving (e i) W (μ.prod μ))(n:ℕ):
    let B:=(Measure.pi (fun _:Fin n=>μ)).prod μ
    MeasurePreserving (fun z:Y=> (((fun i:Fin n=>(e i.val z).1),(e n z).1),((fun i:Fin n=>(e i.val z).2),(e n z).2)))
      W (B.prod B):=by
  let p:=fun z:Y=>fun i:Fin (n+1)=>e i.val z
  have P:MeasurePreserving p W (Measure.pi (fun _:Fin (n+1)=>μ.prod μ)):=by
    exact ⟨Measurable.of_eval (fun i=>(noise i.val).measurable),
      ((ind.precomp (g:=fun i:Fin (n+1)=>i.val) Fin.val_injective).hasLaw_pi (fun i:Fin (n+1)=>(noise i.val).hasLaw)).map_eq⟩
  have D:=measurePreserving_arrowProdEquivProdArrow X X (Fin (n+1)) (fun _=>μ) (fun _=>μ)
  exact ((reserveLast_law μ n).prod (reserveLast_law μ n)).comp (D.comp P)

theorem first_two_of_three {X:Type*}[MeasurableSpace X] (W:Measure X)[IsProbabilityMeasure W]:
    MeasurePreserving (fun z:Fin 3→X=>(z 0,z 1)) (Measure.pi (fun _:Fin 3=>W)) (W.prod W):=by
  let e:=fun (i:Fin 3)(z:Fin 3→X)=>z i
  have H:iIndepFun e (Measure.pi (fun _:Fin 3=>W)):=iIndepFun_pi (X:=fun _ x=>x) (fun _=>aemeasurable_id)
  have J:IndepFun (e 0) (e 1) (Measure.pi (fun _:Fin 3=>W)):=H.indepFun (by decide)
  exact ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),
    (J.hasLaw_prod (measurePreserving_eval _ 0).hasLaw (measurePreserving_eval _ 1).hasLaw).map_eq⟩
#print axioms paired_noise_coordinates
#print axioms first_two_of_three
end KiwiLean.R033
