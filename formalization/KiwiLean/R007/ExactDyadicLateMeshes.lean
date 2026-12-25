import KiwiLean.R007.ExactMovingMeshCover
import Mathlib.MeasureTheory.Measure.Continuity
/-! Genuine finite nets exhaust one fixed, countably observed two-wall event.
The right and left tolerances (the two none labels) are retained at every
level, rather than approximated as an extra time coordinate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
abbrev DyadicCut := Σ k:ℕ,Fin (2^k+1)
def dyadicCutValue (a b:ℝ)(x:DyadicCut):ℝ:=uniformKnot a b (2^x.1) x.2
def innerCutLabel {I:Type}(t:I→ℝ)(x:Bool×Option I):Bool×Option ℝ:=(x.1,x.2.map t)
def refineDyadic (k:ℕ)(i:Fin (2^k+1)):Fin (2^(k+1)+1):=
  ⟨2*i.val,by have H:=i.isLt;rw [pow_succ];omega⟩
theorem refined_cut_value (a b:ℝ)(k:ℕ)(i:Fin (2^k+1)):
    uniformKnot a b (2^(k+1)) (refineDyadic k i)=uniformKnot a b (2^k) i:=by
  dsimp only[refineDyadic,uniformKnot]
  push_cast
  rw [pow_succ]
  field_simp
theorem dyadic_cut_prices_exhaust {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (a b:ℝ)(A:Bool×Option ℝ→Set Ω)(hm:∀i,MeasurableSet (A i))
    (lab:ℕ→Bool×Option DyadicCut)(onto:Function.Surjective lab):
    Tendsto (fun k:ℕ=>P.real {w|∀i:Bool×Option (Fin (2^k+1)),w∈A (innerCutLabel (uniformKnot a b (2^k)) i)})
      atTop (𝓝 (P.real {w|∀j:ℕ,w∈A (innerCutLabel (dyadicCutValue a b) (lab j))})):=by
  let G:=fun k:ℕ=>{w|∀i:Bool×Option (Fin (2^k+1)),w∈A (innerCutLabel (uniformKnot a b (2^k)) i)}
  have me(k:ℕ):MeasurableSet (G k):=by
    suffices G k=⋂i:Bool×Option (Fin (2^k+1)),A (innerCutLabel (uniformKnot a b (2^k)) i) by
      rw[this];exact MeasurableSet.iInter (fun i=>hm _)
    ext w;exact mem_iInter.symm
  have ant:Antitone G:=antitone_nat_of_succ_le (fun k w hw i=>by
    obtain ⟨s,o⟩:=i
    cases o with
    | none => exact hw (s,none)
    | some j => simpa only[innerCutLabel,Option.map_some,refined_cut_value] using hw (s,some (refineDyadic k j)))
  have E:(⋂k,G k)={w|∀j:ℕ,w∈A (innerCutLabel (dyadicCutValue a b) (lab j))}:=by
    ext w;rw [mem_iInter];constructor
    · intro h j;generalize _hlabel:lab j=label;rcases label with ⟨s,o⟩
      cases o with
      | none => exact h 0 (s,none)
      | some z => exact h z.1 (s,some z.2)
    · intro h k i;obtain ⟨s,o⟩:=i
      cases o with
      | none => obtain ⟨j,hj⟩:=onto (s,none);simpa only[hj,innerCutLabel,Option.map_none] using h j
      | some v => obtain ⟨j,hj⟩:=onto (s,some ⟨k,v⟩);simpa only[hj,innerCutLabel,Option.map_some,dyadicCutValue] using h j
  have T:=tendsto_measure_iInter_atTop (fun j=>(me j).nullMeasurableSet) ant ⟨0,measure_ne_top P _⟩
  rw[E] at T
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp T
#print axioms dyadic_cut_prices_exhaust
end KiwiLean.R007.BlockFourier.MacroBridge


