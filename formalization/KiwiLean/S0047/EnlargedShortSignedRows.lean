import KiwiLean.S0047.EnlargedShortSignedColumns
import KiwiLean.S0047.EnlargedTenRowPacking
import KiwiLean.S0047.EnlargedTwelveRowChain
import KiwiLean.S0047.EnlargedTwistedTop
import KiwiLean.S0047.EnlargedTwistedMiddle
import KiwiLean.S0047.EnlargedTwistedBottom
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedTwistedColumns
import KiwiLean.S0047.EnlargedLiteralShortSpecht

/-! The two integral matrices already constructed for the short-row
branches give both signs. The three-block gluing follows
EnlargedFiveRowLayout, starting at the actual packed matrices. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape Shape.ArmPacket ShortTail Greedy Finset
open Contraction

set_option maxHeartbeats 600000 in
theorem ColumnLR.signed_packed_rows_of_arm {m r f b c q v : ℕ} (μ : YoungDiagram)
    (hm : 10 ≤ m)
    (l ys : List ℕ) (rows : μ.rowLens = f::b::c::q::v::l) (six : 6 ≤ f)
    (pos : 0 < v) (F : Fits ys (l.map (min 4)))
    (ysBound : ∀ i ∈ ys, i ≤ 4)
    (someArm : SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys))
    (packed : let w := (f-6)::b::c::q::remain l ys
              let A := Demand.marked m r
              let B := Demand.other m
              ∃ U : Option (Fin w.length) → Finset (Fin A.length),
              ∃ V : Option (Fin w.length) → Finset (Fin B.length),
                (∀ i, (univ.filter (fun j => i ∈ U j)).card = A.get i) ∧
                (∀ i, (univ.filter (fun j => i ∈ V j)).card = B.get i) ∧
                U none = ∅ ∧ (∀ j, (U j).card + (V j).card = j.elim (v-r%2) w.get)) :
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ := by
  obtain ⟨U,V,vU,vV,empty,fill⟩ := packed
  let w := (f-6)::b::c::q::remain l ys
  let D:=m+r/2+r%2
  let ds:=Demand.middle 3 (m-6)
  let a:=optionBits V 0
  let x:=fun i=>a i+capLoad (optionBits U) 0 r 0 i
  let y:=blockLoad (optionBits V) 1 ds.length
  let z:Fin (w.length+1)→ℕ:=Fin.cases 0 fun j=>(lowShort ys).getD j.val 0
  have CU:Counts (optionBits U) 0 (Demand.marked m r):=by
    apply counts_from_matrix;intro i
    simpa only [Nat.zero_add,option_bits_mass] using vU i
  have CV:Counts (optionBits V) 0 (Demand.other m):=by
    apply counts_from_matrix;intro i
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
      x j+y j=(finSuccEquiv w.length j).elim (v-r%2) w.get+extra 0 r j:=by
    have M : blockLoad (optionBits U) 0 4 j=(U (finSuccEquiv w.length j)).card:=option_bits_total U j
    have Z:=fill (finSuccEquiv w.length j);have T:=reg j
    change (U (finSuccEquiv w.length j)).card+(V (finSuccEquiv w.length j)).card=(finSuccEquiv w.length j).elim (v-r%2) w.get at Z
    change a j+(blockLoad (optionBits U) 0 4 j+extra 0 r j)+y j=_
    omega
  have A:(fun j=>x j+y j+z j)=Fin.cases v (fun j:Fin w.length=>w.get j+(lowShort ys).getD j.val 0):=by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [sum,finSuccEquiv_zero];simp [extra,z];omega
    · rw [sum,finSuccEquiv_succ];simp [extra,z]
  rw [A,restore,YoungDiagram.transpose_transpose] at B
  exact B

theorem ColumnLR.signed_packed_rows {m r f b c q v : ℕ} (μ : YoungDiagram)
    (hm : 10 ≤ m) (seeds : ShortArmSeeds)
    (l ys : List ℕ) (rows : μ.rowLens = f::b::c::q::v::l) (six : 6 ≤ f)
    (pos : 0 < v) (F : Fits ys (l.map (min 4))) (M : ys.sum = r)
    (ysBound : ∀ i ∈ ys, i ≤ 4) (P : r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0)
    (packed : let w := (f-6)::b::c::q::remain l ys
              let A := Demand.marked m r
              let B := Demand.other m
              ∃ U : Option (Fin w.length) → Finset (Fin A.length),
              ∃ V : Option (Fin w.length) → Finset (Fin B.length),
                (∀ i, (univ.filter (fun j => i ∈ U j)).card = A.get i) ∧
                (∀ i, (univ.filter (fun j => i ∈ V j)).card = B.get i) ∧
                U none = ∅ ∧ (∀ j, (U j).card + (V j).card = j.elim (v-r%2) w.get)) :
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ := by
  exact signed_packed_rows_of_arm μ hm l ys rows six pos F ysBound
    (arm_of_load seeds ys M ysBound P).2 packed

theorem TwelveResidual.rows_of_seeds (r : ℕ) (seeds : ShortArmSeeds) : TwelveResidual.RowsSupport r := by
  intro μ size H
  rw [staircase_card] at size
  obtain ⟨f,b,c,q,v,l,ys,rows,six,pos,F,M,cap,P,packed⟩ := TwelveResidual.pack_rows size H
  exact signed_packed_rows μ (by decide : 10 ≤ 12) seeds l ys rows six pos F M cap P packed

theorem TenWide.rows_of_seeds {r : ℕ} {μ : YoungDiagram}
    (seeds : ShortArmSeeds) (size : μ.card = 55+2*r) (H : TenWide.Rows μ r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨f,b,c,q,v,l,ys,rows,six,pos,F,M,cap,P,packed⟩ := TenWide.pack_rows size H
  exact signed_packed_rows μ (by decide : 10 ≤ 10) seeds l ys rows six pos F M cap P packed

#print axioms TwelveResidual.rows_of_seeds
#print axioms TenWide.rows_of_seeds
end
end KiwiLean.S0047
