import KiwiLean.R007.ExactPinnedWallStability
/-! Genuine countable two-area cut walls with common Gaussian regression.
The price for joint simultaneous threshold perturbations is independent
of both the mesh cardinality and its density. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal RealInnerProductSpace Topology
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
theorem finite_walls_exhaust (A:ℕ→Set Ω)(hm:∀i,MeasurableSet (A i)):
    Tendsto (fun n=>P.real {w|∀i:Fin (n+1), w∈A i}) atTop (𝓝 (P.real {w|∀i:ℕ,w∈A i})):=by
  let G:=fun n:ℕ=>{w|∀i:Fin (n+1),w∈A i}
  have me(n:ℕ):MeasurableSet (G n):=by
    have e:G n=⋂i:Fin (n+1),A i:=by ext w;exact mem_iInter.symm
    rw[e];exact MeasurableSet.iInter (fun i=>hm i)
  have ant:Antitone G:=by
    intro m n mn w hw i
    exact hw ⟨i.val,by omega⟩
  have E:(⋂n,G n)={w|∀i:ℕ,w∈A i}:=by
    ext w;rw[mem_iInter]
    exact ⟨fun h i=>(h i) ⟨i,by omega⟩,fun h n i=>h i⟩
  have T:=tendsto_measure_iInter_atTop (fun j=>(me j).nullMeasurableSet) ant ⟨0,measure_ne_top P _⟩
  rw [E] at T
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp T

theorem countable_two_area_wall_stability {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (s:ℕ→Bool)(F:ℕ→ℝ→ℝ)(fc:∀i,Continuous (F i)){α:ℝ}(pa:0<α)(fl:∀i y,y∈Icc a b→α≤F i y)
    (z z':Bool→ℝ)(d d':ℕ→ℝ){ε:ℝ}(ep:0≤ε):
    let G:=truePin p h.le;let f:=fun i=>criterion p h.le (s i) (F i) (fc i)
    let κ:=‖freeWing (wing p h.le (fun _=>1) continuous_const)‖*(α/2)
    (∀i,|(d i+pinShift G z (f i))-(d' i+pinShift G z' (f i))|≤ε)→
    |P.real {w|∀i,0≤pinnedTest J G f z d w i}-
      P.real {w|∀i,0≤pinnedTest J G f z' d' w i}|≤2*ε/κ:=by
  intro G f κ e
  let A:=fun (t:Bool→ℝ) (v:ℕ→ℝ) i=>{w:Ω|0≤pinnedTest J G f t v w i}
  have me(t v i): MeasurableSet (A t v i):=measurableSet_le measurable_const
    ((Lp.stronglyMeasurable (J (removeCharges G (f i)))).measurable.add_const _)
  have L:=((finite_walls_exhaust (P:=P) (A z d) (me z d)).sub (finite_walls_exhaust (P:=P) (A z' d') (me z' d'))).abs
  apply le_of_tendsto L
  filter_upwards with n
  exact two_pinned_wall_stability p h J law (fun i:Fin (n+1)=>s i) (fun i=>F i) (fun i=>fc i)
    pa (fun i=>fl i) z z' (fun i=>d i) (fun i=>d' i) ep (fun i=>e i)
#print axioms countable_two_area_wall_stability
end KiwiLean.R007.BlockFourier.MacroBridge


