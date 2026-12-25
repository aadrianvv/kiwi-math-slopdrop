import KiwiLean.R007.ExactPositivePairedGridFloor
import KiwiLean.R007.ExactSortedObservationCover
/-! Unsorted and repeated physical observations use the same positive
floor as a full sorted grid. Neither the order nor the number of the
observation requests affects the bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω I S:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P][Fintype I][Nonempty I]
theorem positive_arbitrary_grid {a b:ℝ}(p:0<a)(h:a<b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (t:S→ℝ)(win:∀i,a≤t i ∧ t i≤b)(lab:I→Bool×Option S)(z:Bool→ℝ)(d:I→ℝ)(B:ℝ):
    let G:=truePin p h.le;let W:=fun i=>(meshWall t (lab i).2).probe
    let f:=fun i=>criterion p h.le (lab i).1 (W i).load (W i).cont
    (∀i,-B≤d i+pinShift G z (f i))→
    positiveGridFloor p h.le B≤P {w|∀i,0≤pinnedTest J G f z d w i}:=by
  intro G W f H
  let u:=fun i:I=>(lab i).2.elim a t
  have uw(i:I):a≤u i ∧ u i≤b:=by
    rcases E:(lab i).2 with _|k
    · simpa only[u,E,Option.elim_none] using And.intro (le_refl a) h.le
    · simpa only[u,E,Option.elim_some] using win k
  obtain ⟨N,T,e,S0,SN,inc,lb,ee⟩:=sorted_cover h.le u uw
  let L:=fun i:I=>((lab i).1,(lab i).2.map (fun _=>e i))
  have lift(i:I):meshWall (fun j:Fin (N+1)=>T j) (L i).2=meshWall t (lab i).2:=by
    rcases E:(lab i).2 with _|k
    · simp [L,E,meshWall]
    · have ek:T (e i)=t k:=by simpa only[u,E,Option.elim_some] using ee i
      simp [L,E,meshWall,ek]
  let g:=fun i=>criterion p h.le (L i).1 (meshWall (fun j:Fin (N+1)=>T j) (L i).2).probe.load
    (meshWall (fun j:Fin (N+1)=>T j) (L i).2).probe.cont
  have eq:g=f:=by funext i;dsimp only[g,f,W];rw[lift i]
  have F:=positive_true_paired_grid p h J law N T S0 SN inc lb L z d B
  change (∀i,-B≤d i+pinShift G z (g i))→positiveGridFloor p h.le B≤P {w|∀i,0≤pinnedTest J G g z d w i} at F
  rw [eq] at F
  exact F H
#print axioms positive_arbitrary_grid
end KiwiLean.R007.BlockFourier.MacroBridge
