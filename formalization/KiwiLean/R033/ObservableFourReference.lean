import KiwiLean.R033.PhysicalPairReference
import KiwiLean.R033.WindowChainBridge
/-! The two signs of each of the two opposite orderings give four genuinely
independent reference samples on the same three-replica world as the
original polynomial. All test identities hold simultaneously in real time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

-- Read the two independent signs in one ordering.
def pairPick {X:Type*}(sg:Bool)(z:X×X):X:=if sg then z.2 else z.1
-- Read the independent end before selecting the sign.
def fourPick {X:Type*}(rev sg:Bool)(z:(X×X)×(X×X)):X:=pairPick sg (pairPick rev z)

theorem physical_four_reference {Y:Type}[MeasurableSpace Y]
    (F:FBM.{0} (1/2))(W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(ind:iIndepFun e W)(noise:∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))(H:ℕ):
    ∃Q:PathLaw (windowKernel 2 ((H:ℝ)+2)),∃p:(Fin 3→Y)→(Q.Ω×Q.Ω)×(Q.Ω×Q.Ω),
    MeasurePreserving p (Measure.pi (fun _:Fin 3=>W)) ((Q.μ.prod Q.μ).prod (Q.μ.prod Q.μ)) ∧
    ∀(z:Fin 3→Y)(rev sg:Bool)(t:ℝ),Q.X t (fourPick rev sg (p z))=
      ∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2)
        (pairPick sg (e i (if rev then z 1 else z 0))) t:=by
  obtain ⟨Q,p,P,get⟩:=physical_pair_reference F window_chain_ready W e ind noise H
  let f:=fun z:Fin 3→Y=>(p (z 0),p (z 1))
  have law:MeasurePreserving f (Measure.pi (fun _:Fin 3=>W)) ((Q.μ.prod Q.μ).prod (Q.μ.prod Q.μ)):=
    (P.prod P).comp (first_two_of_three W)
  refine ⟨Q,f,law,?_⟩
  intro z rev sg t
  cases rev <;>cases sg
  · exact (get (z 0) t).1
  · exact (get (z 0) t).2
  · exact (get (z 1) t).1
  · exact (get (z 1) t).2
#print axioms physical_four_reference
end KiwiLean.R033
