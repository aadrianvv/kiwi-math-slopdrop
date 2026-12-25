import KiwiLean.S0047.EnlargedTwistedHall
import KiwiLean.S0047.EnlargedTwistedRestore
import KiwiLean.S0047.EnlargedTwistedTop
import KiwiLean.S0047.EnlargedTwistedMiddle
import KiwiLean.S0047.EnlargedTwistedBottom
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedTwistedColumns
import KiwiLean.S0047.EnlargedLiteralShortSpecht
import KiwiLean.S0047.BalancedArmCertifiedSeeds

/-! The entire small-first-four-rows case of the three-block construction,
for target width between six and two less than twice the staircase index.
Every input below describes the literal desired Young diagram. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket Contraction Finset
open scoped BigOperators

private lemma slot_counts {w:ℕ} (V:ℕ→Fin w→ℕ) (o:ℕ) (ds:List ℕ)
    (H:∀i:Fin ds.length,(∑j,V (o+i.val) j)=ds.get i):Counts V o ds:=by
  induction ds generalizing o with
  | nil=>trivial
  | cons x xs ih=>
    constructor
    · simpa only [Fin.val_zero,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero] using H (0:Fin (x::xs).length)
    · apply ih
      intro i;have X:=H i.succ
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using X

theorem both_of_small_four_rows {m r h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram)
    (hm:22≤m) (hr:0<r) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (l:List ℕ) (rows:μ.rowLens=h₁::h₂::h₃::q::q₅::l) (six:6≤h₁)
    (fit:h₁≤2*m-2) (pos:0<q₅):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  obtain ⟨ys,F,_,_,someArm,ysBound,_,U,V,vU,vV,empty,fill⟩:=
    low_target_with_specht_of checkedShortArmSeeds μ hm hr R area low l rows six fit pos
  let w:=(h₁-6)::h₂::h₃::q::remain l ys
  let D:=m+r/2+r%2
  let ds:=Demand.middle 3 (m-6)
  let a:=optionBits V 0
  let x:=fun i=>a i+capLoad (optionBits U) 0 r 0 i
  let y:=blockLoad (optionBits V) 1 ds.length
  let z:Fin (w.length+1)→ℕ:=Fin.cases 0 fun j=>(lowShort ys).getD j.val 0
  have CU:Counts (optionBits U) 0 (Demand.marked m r):=by
    apply slot_counts;intro i
    simpa only [Nat.zero_add,option_bits_mass] using vU i
  have CV:Counts (optionBits V) 0 (Demand.other m):=by
    apply slot_counts;intro i
    simpa only [Nat.zero_add,option_bits_mass] using vV i
  have CV':(∑j,a j)=m-2 ∧ Counts (optionBits V) 1 ds:=CV
  have E : ∀ i : ℕ, i < 4 → optionBits U (0+i) 0=0 := fun i _ => option_bits_empty U empty (0+i)
  obtain ⟨hx,u,p,top⟩:=standalone_top (D:=D) (by omega:6≤m) (by omega)
    a (option_bits_bound V 0) CV'.1 (optionBits U) (option_bits_bound U) 0 E CU
  obtain ⟨s,mid⟩:=standalone_middle (D:=D) (by decide:2≤3) (optionBits V) (option_bits_bound V)
    (m-6) 1 (by omega) (by dsimp only [D];omega) CV'.2
  have middleStop:3+(m-6)=m-3:=by omega
  rw [middleStop] at mid
  obtain ⟨hb,t,bot⟩:=standalone_bottom (D:=D) (by dsimp only [D];omega) someArm
  obtain ⟨restore,short⟩:=low_restore μ l ys rows six F
  have zEq:layout z=hAdd (rect 6 1) (tailDiagram ys):=short.trans (low_short_shape ys ysBound)
  rw [←zEq] at hb bot
  obtain ⟨left,right,number,shortCols⟩:=three_ordered_columns (m:=m) (b:=r/2) (s:=1+r%2) (by omega) (by omega)
  have sizeA:(enlarged m (r/2) (1+r%2) (by omega) (by omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D];omega
  have B:=twisted_layout (k:=3) (h:=6) (L:=3) (U:=m-3) left right
    (enlarged_self_transpose ..) (hAdd_bounded top.2.choose mid.2.choose) sizeA shortCols number x y z
    (Nat.lt_succ_of_le hx) hb p s t _ _ _ (by omega) (fun _ I=>I.1) (fun _ I=>I.2) (fun _ I=>I.1)
    (fun _ I=>I) top mid bot
  have reg (j:Fin (w.length+1)):
      a j+y j=(V (finSuccEquiv w.length j)).card:=by
    have H:=option_bits_total V j
    have len:(Demand.other m).length=1+ds.length:=by simp [Demand.other,ds];omega
    calc a j+y j=blockLoad (optionBits V) 0 (1+ds.length) j:=by
           rw [block_append];simp only [a,y,blockLoad,Finset.sum_range_one,Nat.zero_add]
         _=blockLoad (optionBits V) 0 (Demand.other m).length j:=
           congrArg (fun t=>blockLoad (optionBits V) 0 t j) len.symm
         _=_:=H
  have sum (j:Fin (w.length+1)):
      x j+y j=(finSuccEquiv w.length j).elim (q₅-r%2) w.get+extra 0 r j:=by
    have M : blockLoad (optionBits U) 0 4 j=(U (finSuccEquiv w.length j)).card:=option_bits_total U j
    have Z:=fill (finSuccEquiv w.length j);have T:=reg j
    change (U (finSuccEquiv w.length j)).card+(V (finSuccEquiv w.length j)).card=(finSuccEquiv w.length j).elim (q₅-r%2) w.get at Z
    change a j+(blockLoad (optionBits U) 0 4 j+extra 0 r j)+y j=_
    omega
  have A:(fun j=>x j+y j+z j)=Fin.cases q₅ (fun j:Fin w.length=>w.get j+(lowShort ys).getD j.val 0):=by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [sum,finSuccEquiv_zero];simp [extra,z];omega
    · rw [sum,finSuccEquiv_succ];simp [extra,z]
  rw [A,restore,YoungDiagram.transpose_transpose] at B
  exact B
#print axioms both_of_small_four_rows
end
end KiwiLean.S0047.ColumnLR
