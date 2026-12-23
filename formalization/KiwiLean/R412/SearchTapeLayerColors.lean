import KiwiLean.R412.SearchTapeCollectPages
import KiwiLean.R412.SearchTapeBatchBudget
import KiwiLean.R412.ColorTape

/-! All item colour pages for a layer are actually collected, including
the default profile slot and every physical cell path slot. The decode
preserves the original random sample without rerunning an old batch. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts Shifts.Exact
variable {X J:Type} {M t:ℕ}

def colourPages (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (keys:List (Option J)) (scale:Option J→Fraction×ℕ) (coins:Option J→Fin t→Fin M→X→Word×ℕ)
    (d:Option J→X→X→Fraction×ℕ) :=
  let f (i:Option J):=let v:=scale i;let q:=firstBatch hm xs root eq tag v.1 (coins i) (d i)
                       (q.1,v.2+q.2+3)
  collectPages f keys

def colourAt (rows:List (Option J×SplitRows X M)) (root:X) (item:Option J→Option J→Bool×ℕ)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) (j:Option J) (i:Fin M) (x:X) :=
  let s:=firstCell item (⟨[],[]⟩:SplitRows X M) j rows
  let c:=firstCell tag root (i,x) s.1.names
  (c.1,s.2+c.2+3)

def wireColours (rows:List (Option J×SplitRows X M)) (root:X) (item:Option J→Option J→Bool×ℕ)
    (tag:Fin M×X→Fin M×X→Bool×ℕ) : Colors X J M :=
  ⟨fun i x=>(colourAt rows root item tag none i x).1,fun j i x=>(colourAt rows root item tag (some j) i x).1⟩

theorem colourPages_read [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    (Q:Layer X J) (v a:ℚ) (hm:0<M) (xs:List X) (root:X) (all:∀x,x∈xs) (once:xs.Nodup)
    (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ) (item:Option J→Option J→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (T:∀a b,(tag a b).1=true ↔ a=b)
    (P:∀a b,(item a b).1=true ↔ a=b) (keys:List (Option J)) (cover:∀i,i∈keys)
    (scale:Option J→Fraction×ℕ) (S:∀i,(scale i).1.valid ∧ (scale i).1.read=Layer.scale a v i)
    (coins:Option J→Fin t→Fin M→X→Word×ℕ) (d:Option J→X→X→Fraction×ℕ) (u:Layer.Coins X J M t)
    (C:∀j u' i x,value (coins j u' i x).1=(u j u' i x).val)
    (D:∀i x y,(d i x y).1.valid ∧ (d i x y).1.read=Q.table i x y) :
    (colourPages hm xs root eq tag keys scale coins d).1.map (fun rows=>wireColours rows root item tag)=
      Q.color v a xs hm u := by
  let f (i:Option J):=let v:=scale i;let q:=firstBatch hm xs root eq tag v.1 (coins i) (d i)
                       (q.1,v.2+q.2+3)
  let get (i:Option J):=Q.item v a xs hm i (u i)
  let z:=collectPages f keys
  have H (j:Option J) : (f j).1.map (fun p=>p.decode root hm eq tag)=get j := by
    have B:=firstBatch_read hm xs root all once eq tag E T (scale j).1 (coins j) (d j) (u j) (S j).1 (C j)
      (fun x y=>(D j x y).1)
    have G:(fun x y=>(d j x y).1.read)=Q.table j:=funext fun x=>funext fun y=>(D j x y).2
    exact B.trans (by rw [G,(S j).2];rfl)
  have ih (j) : (f j).1.isSome=(get j).isSome := by rw [←H,Option.isSome_map]
  have yes : z.1.isSome=true ↔ ∀j,(get j).isSome=true := by
    change (collectPages f keys).1.isSome=true ↔ _;rw [collectPages_true];simp [cover,ih]
  change z.1.map _=_
  unfold Layer.color
  cases h:z.1 with
  | none=>
    have no:¬∀j,(get j).isSome=true := fun t=>by have s:=yes.mpr t;rw [h] at s;contradiction
    rw [dite_eq_right no];rfl
  | some rows=>
    have ok:∀j,(get j).isSome=true := yes.mp (h ▸ rfl)
    rw [dite_eq_left ok]
    have same (j:Option J) (i:Fin M) (x:X) : (colourAt rows root item tag j i x).1=((get j).get (ok j)).colors i x := by
      let r:=firstCell item (⟨[],[]⟩:SplitRows X M) j rows
      have N:(f j).1=some r.1:=collectPages_lookup item P f keys rows h _ j (cover j)
      have V:get j=some (r.1.decode root hm eq tag) := (H j).symm.trans (congrArg (Option.map _) N)
      have G:(get j).get (ok j)=r.1.decode root hm eq tag:=Option.some.inj ((Option.some_get (ok j)).trans V)
      exact (congrArg (fun c:Split X M=>c.colors i x) G).symm
    apply congrArg some
    exact congrArg₂ Colors.mk (funext fun i=>funext fun x=>same none i x)
      (funext fun j=>funext fun i=>funext fun x=>same (some j) i x)

theorem colourPages_fee (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (keys:List (Option J)) (scale:Option J→Fraction×ℕ) (coins:Option J→Fin t→Fin M→X→Word×ℕ)
    (d:Option J→X→X→Fraction×ℕ) (w c k e:ℕ)
    (S:∀i∈keys,(scale i).1.width≤w ∧ (scale i).2≤k)
    (C:∀i∈keys,∀j p x,(coins i j p x).1.length≤M+5 ∧ (coins i j p x).2≤c)
    (D:∀i∈keys,∀x y,(d i x y).1.width≤w ∧ (d i x y).2≤k)
    (E:∀x y,(eq x y).2≤e) (T:∀a b,(tag a b).2≤e) :
    (colourPages hm xs root eq tag keys scale coins d).2≤
      1+keys.length*((k+(1+t*(batchFee xs.length M w c k e+3)+(t+1)*(t+2)+3)+3)+4) := by
  apply collectPages_fees
  intro i hi
  exact Nat.add_le_add_right (Nat.add_le_add (S i hi).2
    (firstBatch_fee hm xs root eq tag (scale i).1 (coins i) (d i) w c k e (S i hi).1 (C i hi) (D i hi) E T)) 3

#print axioms colourPages_read
#print axioms colourPages_fee
end KiwiLean.R412.BitWork
