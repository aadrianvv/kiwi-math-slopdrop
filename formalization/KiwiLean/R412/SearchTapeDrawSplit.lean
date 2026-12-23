import KiwiLean.R412.SearchTapeCarrierNames
import KiwiLean.R412.PartitionTape

/-! Decode the accepted split from actually stored finite rows and select
the first accepted batch without computing any later candidate. Rejected
batches incur charges even when the entire finite tape fails. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Shifts Shifts.Exact
variable {X α β : Type} {M T : ℕ}

def SplitRows.decode (s : SplitRows X M) (root : X) (hm : 0<M)
    (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) : Split X M where
  colors i x := (firstCell tag root (i,x) s.names).1
  index x := (firstCell eq ⟨0,hm⟩ x s.pads).1

theorem stored_split_read [Fintype X] [DecidableEq X] (hm : 0<M) (xs : List X) (root:X)
    (cover : ∀x,x∈xs) (q : Fin M→X→X) (d : X→X→ℚ) (p : ℚ)
    (colour : Fin M→X→X×ℕ) (named same : Fin M→X→X→Bool×ℕ) (near : X→X→Bool×ℕ)
    (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (eqOK : ∀u v,(eq u v).1=true ↔ u=v) (tagOK : ∀u v,(tag u v).1=true ↔ u=v)
    (V : ∀i x,(colour i x).1=q i x) (F : ∀i x y,(named i x y).1=true ↔ q i x=y)
    (E : ∀i x y,(same i x y).1=true ↔ q i x=q i y) (N : ∀x y,(near x y).1=true ↔ d x y≤p) :
    (storeSplit hm xs colour named same near).1.decode root hm eq tag=
      ⟨Bump.Tower.code xs q,padIndex d p q hm⟩ := by
  apply congrArg₂ Split.mk
  · funext i x
    have H:=firstCell_printed tag tagOK root (nameOne xs colour named)
      ((List.finRange M) ×ˢ xs) (i,x) (List.mem_product.mpr ⟨List.mem_finRange _,cover x⟩)
    exact H.trans (nameOne_eq xs q colour named V F (i,x))
  funext x
  have H:=firstCell_printed eq eqOK ⟨0,hm⟩ (padOne hm xs near same) xs x (cover x)
  exact H.trans (padOne_eq hm xs cover d p q near same N E x)

def drawStore (hm : 0<M) (xs : List X)
    (colour : Fin M→X→X×ℕ) (named same : Fin M→X→X→Bool×ℕ) (near small : X→X→Bool×ℕ) :
    Option (SplitRows X M)×ℕ :=
  let c:=checkPartition xs near small same named
  if c.1 then let s:=storeSplit hm xs colour named same near
              (some s.1,c.2+s.2+3)
  else (none,c.2+2)

theorem drawStore_read [Fintype X] [DecidableEq X] (hm : 0<M) (xs : List X) (root:X)
    (cover : ∀x,x∈xs) (once : xs.Nodup) (d : X→X→ℚ) (U : ℚ) (u : Batch X M)
    (colour : Fin M→X→X×ℕ) (named same : Fin M→X→X→Bool×ℕ) (near small : X→X→Bool×ℕ)
    (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (eqOK : ∀a b,(eq a b).1=true ↔ a=b) (tagOK : ∀a b,(tag a b).1=true ↔ a=b)
    (V : ∀i x,(colour i x).1=raw d U xs u i x)
    (F : ∀i x y,(named i x y).1=true ↔ raw d U xs u i x=y)
    (E : ∀i x y,(same i x y).1=true ↔ raw d U xs u i x=raw d U xs u i y)
    (N : ∀x y,(near x y).1=true ↔ d x y≤U/(8*M)) (S : ∀x y,(small x y).1=true ↔ d x y<U) :
    (drawStore hm xs colour named same near small).1.map (fun v=>v.decode root hm eq tag)=draw d U xs hm u := by
  let c:=checkPartition xs near small same named
  have C:=checkPartition_read xs cover once near small same named d U _ N S E F
  have R:=stored_split_read hm xs root cover _ d _ colour named same near eq tag eqOK tagOK V F E N
  unfold drawStore draw; dsimp only
  rw [←C]
  by_cases h:c.1=true
  · rw [ite_eq_left h,ite_eq_left h]; exact congrArg some R
  rw [ite_eq_right h,ite_eq_right h]; rfl

theorem drawStore_cost (hm : 0<M) (xs : List X) (colour : Fin M→X→X×ℕ)
    (named same : Fin M→X→X→Bool×ℕ) (near small : X→X→Bool×ℕ) (k : ℕ)
    (V : ∀i x,(colour i x).2≤k) (F : ∀i x y,(named i x y).2≤k) (E : ∀i x y,(same i x y).2≤k)
    (N : ∀x y,(near x y).2≤k) (S : ∀x y,(small x y).2≤k) :
    (drawStore hm xs colour named same near small).2≤partitionBill xs.length M k+splitBill xs.length M k+3 := by
  have C:=checkPartition_work xs near small same named k N S E F
  have P:=storeSplit_cost hm xs colour named same near k V F E N
  unfold drawStore; dsimp only; split <;> omega

def firstSuccess (f : α→Option β×ℕ) : List α→Option β×ℕ
  | []=>(none,1)
  | j::r=>let v:=f j
          match v.1 with
          | some p=>(some p,v.2+3)
          | none=>let h:=firstSuccess f r; (h.1,v.2+h.2+3)

theorem firstSuccess_result (f : α→Option β×ℕ) (l : List α) :
    (firstSuccess f l).1=l.findSome? (fun j=>(f j).1) := by
  induction l with
  | nil=>rfl
  | cons j r ih=>cases e:(f j).1 <;> simp [firstSuccess,List.findSome?,e,ih]

theorem firstSuccess_work (f : α→Option β×ℕ) (l : List α) (K:ℕ) (h:∀j∈l,(f j).2≤K) :
    (firstSuccess f l).2≤1+l.length*(K+3) := by
  induction l with
  | nil=>simp [firstSuccess]
  | cons j r ih=>
    have H:=h j (List.mem_cons_self ..)
    have R:=ih (fun u e=>h u (List.mem_cons_of_mem _ e))
    cases e:(f j).1 <;> simp only [firstSuccess,e,List.length_cons,Nat.succ_mul] <;> omega

#print axioms stored_split_read
#print axioms drawStore_read
#print axioms drawStore_cost
#print axioms firstSuccess_work
end KiwiLean.R412.BitWork
