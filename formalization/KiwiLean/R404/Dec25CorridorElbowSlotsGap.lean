import KiwiLean.R404.Dec25CorridorElbowCutPrice
import KiwiLean.R404.Dec25CorridorSlotGap

/-! The common gap / exponentially likely overlap alternative really
holds for each used slot of the *literal latched* L network. Only
the usual physical level catalogue and scalar scale inequalities enter;
in particular no assertion about the stochastic child reads is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

private theorem smaller_clear {T:Finset ℤ}{v:ℤ}{a b:ℕ}(ab:a≤b)(clr:offLevels T v b):offLevels T v a:=by
  intro i hi
  rcases clr i hi with l|r <;> omega

private theorem shift_avoided {U:Rect}{c:Site}{q:Quadrant}{s r w n:ℕ}{base:Bool→ℤ}{T:Bool→Finset ℤ}{i:Bool×Fin n}
    (act:crossActive (elbowLevels c q s) base r w (elbowExtra T c q s) (elbowBaseDomain U c q) i):
    crossCenter (elbowLevels c q s) base r i∉boxAround (shiftedCut c q s) w:=by
  intro near
  have cut:=act.2 _ (Finset.mem_insert_self (axisCoord (!i.1) (shiftedCut c q s)) _)
  rw [boxAround_eq_prod] at near
  obtain ⟨⟨xl,xh⟩,yl,yh⟩:=near
  generalize hp:crossCenter (elbowLevels c q s) base r i=p at cut xl xh yl yh
  cases b:i.1 <;> simp only [b,Bool.not_false,Bool.not_true,axisCoord,
    Bool.false_eq_true,ite_true,ite_false] at cut <;> omega

private theorem gate_on {c:Site}{q:Quadrant}{s r n:ℕ}(base:Bool→ℤ)(i:Bool×Fin n):
    elbowRail (shiftedCut c q s) q i.1 (crossCenter (elbowLevels c q s) base r i):=by
  rcases i with ⟨b,j⟩
  cases b <;> rfl

theorem elbow_slots_gap {U:Rect}{c:Site}{q:Quadrant}{T:Bool→Finset ℤ}{base:Bool→ℤ}
    {r h H n d:ℕ}{P Q:Set Site}(frame:ElbowFrame U c q T base r h H n P Q)
    (fd:∀b,FixedBy (T false) (T true) (elbowRect U c q b).sites)
    (dH:d≤2*H)(dw:r+d≤h+1):
    let s:=3*(h+1)
    let L:=elbowLevels c q s
    let E:=elbowExtra T c q s
    let V:=fun i:Bool×Fin n=>boxAround (crossCenter L base r i) r
    let active:=crossActive (n:=n) L base r (r+(h+1)+2) E (elbowBaseDomain U c q)
    ∀v:Slot (Bool×Fin n),usedSlot active Prod.fst v →
      let S:=(elbowRect U c q (childSide Prod.fst v)).sites
      let A:=childLeft P V v
      let B:=childRight Q V v
      separatedAt d (A∩S) (B∩S) ∨ ∀col:Bool,
        (siteLaw critical).real (colourCross S A B col)ᶜ≤(1/2:ℝ)^(r+1):=by
  let s:=3*(h+1)
  let L:=elbowLevels c q s
  let E:=elbowExtra T c q s
  let D:=elbowBaseDomain U c q
  let w:=r+(h+1)+2
  have sub:∀b,T b⊆E b:=fun _ _ h=>Finset.mem_insert_of_mem h
  apply slot_gap_or_many (fun j=>(elbowRect U c q j).sites) P Q Prod.fst
    (crossActive (n:=n) L base r w E D) (crossCenter L base r) (T false) (T true)
    dw fd frame.source frame.sink
  · exact fun a pa b pb=>lt_of_le_of_lt dH (frame.bankGap a pa b pb)
  · intro i ai
    obtain ⟨cx,cy⟩:=cross_clear_limited sub frame.clear i ai.2
    exact ⟨smaller_clear (by omega) cx,smaller_clear (by omega) cy⟩
  intro i j op ai _
  apply elbow_opposite_apart (gate_on base i) (op ▸ gate_on base j)
  exact shift_avoided ai

#print axioms elbow_slots_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

