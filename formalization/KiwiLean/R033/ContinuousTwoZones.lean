import KiwiLean.R033.TwoZonePrice
import KiwiLean.R033.ContinuousWallPrice
/-! Relative probability for two actual continuous barriers. Only their
difference needs a summable envelope; the shell majorant itself may
jump at integers. The sampled countable grid is just a proof device. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology
theorem continuous_two_zone_price : ∃L:ℝ,0≤L ∧ ∀{a b:ℝ},0<a→2*a≤b→
  ∀(Q:PathLaw (windowKernel a b))(S:Set ℝ),S.Nonempty→
  ∀(f g:ℝ→ℝ),Continuous f→Continuous g→∀(s c:ℝ)(e:ℕ→ℝ),
  (∀j,0≤e j)→Summable e→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤g x)→
  (∀x∈S,f x≤g x+e (distanceZone x s)+e (distanceZone x c))→
    Q.μ.real (below Q.X S f)≤exp (L*∑'j:ℕ,e j)*Q.μ.real (below Q.X S g):=by
  obtain ⟨L,lp,M⟩:=two_zone_price
  refine ⟨L,lp,?_⟩
  intro a b ha hab Q S ne f g cf cg s c e ep es band kp R
  let := ne.to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥S)
  let t:=fun i:ℕ=>(z i:ℝ)
  have E (d:ℝ→ℝ) (hd:Continuous d):below Q.X S d={w|∀i,Q.X (t i) w≤d (t i)}:=by
    ext w
    constructor
    · exact fun h i=>h _ (z i).2
    · intro h x hx
      exact hz.induction_on (p:=fun v=>Q.X v w≤d v) ⟨x,hx⟩
        (isClosed_le ((Q.cont w).comp continuous_subtype_val) (hd.comp continuous_subtype_val)) h
  rw [E f cf,E g cg]
  have B:=M ha hab Q t (g∘t) s c e ep es (fun i=>band _ (z i).2) (fun i=>kp _ (z i).2)
  have sub:{w|∀i,Q.X (t i) w≤f (t i)}⊆
      {w|∀i,Q.X (t i) w≤(g∘t) i+e (distanceZone (t i) s)+e (distanceZone (t i) c)}:=
    fun _ hw i=>(hw i).trans (R _ (z i).2)
  exact (measureReal_mono sub).trans B
#print axioms continuous_two_zone_price
end KiwiLean.R033
