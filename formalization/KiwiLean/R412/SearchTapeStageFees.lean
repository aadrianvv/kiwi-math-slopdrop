import KiwiLean.R412.SearchTapeClockStageJoin
import KiwiLean.R412.SearchTapeClockHistory
import KiwiLean.R412.SearchTapePatchBudget
import KiwiLean.R412.SearchTapeOldLookup
import KiwiLean.R412.SearchTapeLayerSquareCost

/-! The cost of the actual construction of a fresh metric row is paid
before its reduced words are cached. Here every requested colour is
looked up in the actual successful split rows, and every ancestor is
looked up in the actual bounded-length history. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid
variable {X I J:Type} {M t N m:ℕ}

def storedColourFee (n r M k:ℕ):=(1+r*(k+3))+(1+(M*n)*(k+3))+3
theorem colourAt_fee (rows:List (Option J×SplitRows X M)) (root:X)
    (item:Option J→Option J→Bool×ℕ) (tag:Cell X M→Cell X M→Bool×ℕ) (n k:ℕ)
    (D:∀u∈rows,u.2.Dim n) (I:∀u v,(item u v).2≤k) (T:∀u v,(tag u v).2≤k)
    (j:Option J) (i:Fin M) (x:X):(colourAt rows root item tag j i x).2≤storedColourFee n rows.length M k:=by
  let r:=firstCell item (⟨[],[]⟩:SplitRows X M) j rows
  have dim:r.1.Dim n:=property_of_fetch item _ (fun z=>z.Dim n) j rows ⟨Nat.zero_le _,Nat.zero_le _⟩ D
  have A:=firstCell_cost item k I (⟨[],[]⟩:SplitRows X M) j rows
  have B:=(firstCell_cost tag k T root (i,x) r.1.names).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ dim.1) 1)
  exact Nat.add_le_add_right (Nat.add_le_add A B) 3

structure LiveStep.Limits (L:LiveStep X I M t) (w k:ℕ):Prop where
  pos:1≤w
  eq:∀x y,(L.eq x y).2≤k
  tag:∀u v,(L.tag u v).2≤k
  item:∀u v,(L.item u v).2≤k
  mass:∀i∈L.names,(L.mass i).1.width≤w ∧ (L.mass i).2≤k
  support:∀i∈L.names,∀x,(L.support i x).2≤k
  blocked:∀x,(L.blocked x).2≤k
  path:∀i x y,(L.path i x y).1.width≤w ∧ (L.path i x y).2≤k
  profile:∀x y,(L.profile x y).1.width≤w ∧ (L.profile x y).2≤k
  width:L.width.1.width≤w ∧ L.width.2≤k
  small:L.small.1.width≤w ∧ L.small.2≤k
  theta:L.theta.1.width≤w ∧ L.theta.2≤k
  cap:L.cap.1.width≤w ∧ L.cap.2≤k
  scale:L.scale.1.width≤w ∧ L.scale.2≤k
  bySlot:∀i,(L.bySlot i).1.width≤w ∧ (L.bySlot i).2≤k
  colours:∀a z e x,(L.colours a z e x).1.length≤M+5 ∧ (L.colours a z e x).2≤k
  fresh:∀z e x,(L.fresh z e x).1.length≤M+5 ∧ (L.fresh z e x).2≤k

def splicedFee (n pages M N k:ℕ):=tagBill (N+1) N n M k+storedColourFee n pages M k+oldLookup n k+2*k+6
theorem LiveStep.patch_limits [Fintype X] [DecidableEq X] (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M)
    (s:TapeStage X M) (h:ℕ) (hn:h≤N) (u:Kit.Deal X M t) (H:L.Fields Q hm s h u) (w k:ℕ) (P:L.Limits w k)
    (S:s.Dim L.xs.length h) (O:∀x y,(pageRead L.eq s.costs x y).1.width≤w)
    (col:List (Option (Cell X M)×SplitRows X M)) (len:col.length=L.pages.length) (dim:∀v∈col,v.2.Dim L.xs.length)
    (i:Slot X (Cell X M) M) :
    (physicalPatch s L.eq L.tag L.item h col L.blocked L.path L.profile i).Limits w
      (splicedFee L.xs.length L.pages.length M N k) :=by
  let n:=L.xs.length;let cap:=splicedFee n L.pages.length M N k
  have sk:k≤cap:=by dsimp only [cap,splicedFee];omega
  have E:=(storedTower_visits s.tree hm L.eq L.tag n (N+1) N k k S.2.1 (S.1 ▸ (hn.trans (Nat.le_succ N)))
    P.eq P.tag h hn).1
  have C (j a x): (colourAt col s.tree.root L.item L.tag j a x).2≤storedColourFee n L.pages.length M k:=by
    simpa only [len] using colourAt_fee col s.tree.root L.item L.tag n k dim P.item P.tag j a x
  refine ⟨fun x y=>(P.eq x y).trans sk,?_,?_,fun x=>(P.blocked x).trans sk,?_,
    fun x y=>⟨(H.path i.1 x y).1,(P.path i.1 x y).1,(P.path i.1 x y).2.trans sk⟩,?_,
    fun x y=>⟨(H.profile x y).1,(P.profile x y).1,(P.profile x y).2.trans sk⟩⟩
  · intro x
    have H:=Nat.add_le_add_right (Nat.add_le_add (E i.1.1 x) (P.eq (s.tree.col L.tag h i.1.1 x).1 i.1.2)) 3
    exact H.trans (by dsimp only [splicedFee,n] at *;omega)
  · intro x
    have U:=Nat.add_le_add_right (Nat.add_le_add (C none i.2.1 x) (P.eq (colourAt col s.tree.root L.item L.tag none i.2.1 x).1 i.2.2.1)) 3
    exact U.trans (by dsimp only [splicedFee,n] at *;omega)
  · intro x;exact (C (some i.1) i.2.2.2.1 x).trans (by dsimp only [splicedFee,n] at *;omega)
  intro x y
  have A:=(pageRead_cost L.eq k P.eq s.costs x y).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ S.2.2) 1)
  exact ⟨H.old x y,O x y,A.trans (by change oldLookup n k≤_;dsimp only [splicedFee,n] at *;omega)⟩

theorem LiveStep.bump_fee [Fintype X] [DecidableEq X] (L:LiveStep X I M t) (Q:Kit X I M N m) (hm:0<M)
    (s:TapeStage X M) (h:ℕ) (hn:h≤N) (u:Kit.Deal X M t) (H:L.Fields Q hm s h u) (w k:ℕ) (P:L.Limits w k)
    (S:s.Dim L.xs.length h) (O:∀x y,(pageRead L.eq s.costs x y).1.width≤w)
    (col:List (Option (Cell X M)×SplitRows X M)) (len:col.length=L.pages.length) (dim:∀v∈col,v.2.Dim L.xs.length)
    (i:Slot X (Cell X M) M) (x:X) :
    (L.bump s h col i x).1.width≤patchWidth L.names.length w ∧
    (L.bump s h col i x).2≤patchBill L.xs.length L.names.length w (splicedFee L.xs.length L.pages.length M N k) :=by
  let p:=physicalPatch s L.eq L.tag L.item h col L.blocked L.path L.profile i
  have B:=physicalPatch_reads Q hm s L.eq H.eq L.tag L.item h col L.blocked L.path L.profile
    H.blocked H.path H.profile H.old i
  let z:=splicedFee L.xs.length L.pages.length M N k
  have K:k≤z:=by dsimp only [z,splicedFee];omega
  have V:=p.markPage_exact _ B Q.labels L.mass L.support L.xs s.tree.root L.names L.theta.1 H.theta.1
    H.all H.labelOnce H.labels H.mass H.support
  have W:=L.patch_limits Q hm s h hn u H w k P S O col len dim i
  exact W.valueWord_fee P.pos L.mass L.support L.xs s.tree.root L.names L.theta.1 L.cap.1 L.scale.1 V
    ⟨H.theta.1,P.theta.1⟩ ⟨H.cap.1,P.cap.1⟩ P.scale.1 i.2.2.2.2 x
    (fun a ha=>⟨(P.mass a ha).1,(P.mass a ha).2.trans K⟩) (fun a ha x _=>(P.support a ha x).trans K)

#print axioms colourAt_fee
#print axioms LiveStep.patch_limits
#print axioms LiveStep.bump_fee
end KiwiLean.R412.BitWork
