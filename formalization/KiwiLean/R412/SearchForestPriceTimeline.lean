import KiwiLean.R412.SearchForestPriceBits
import KiwiLean.R412.SearchForestPlanCore

/-! The other arithmetic step of the real forest weighting loop: use the
newly constructed tree, actually query its distance, and update the
price directly on bounded binary data. -/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type}

def smallWord (w:ℕ) : ℕ→Word×ℕ
  | 0 => ([],1)
  | n+1 => let t:=smallWord w n; let u:=evalBinary w .plus t.1 [true]; (u.1,t.2+u.2+2)
theorem smallWord_len (w n:ℕ) : (smallWord w n).1.length≤w := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k => exact evalBinary_width w .plus (smallWord w k).1 [true]
theorem smallWord_val (w n:ℕ) (hn:n<2^w) : value (smallWord w n).1=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H:=ih (show n<2^w by omega)
    have cap:value (smallWord w n).1+value [true]<2^w := by rw [H]; exact hn
    exact (evalBinary_value w .plus _ _ cap).trans (by change value (smallWord w n).1+1=_; rw [H])
theorem smallWord_work (w n:ℕ) (hw:1≤w) : (smallWord w n).2≤1+n*(220*(w+2)^2+2) := by
  induction n with
  | zero => simp [smallWord]
  | succ n ih =>
    have H:=evalBinary_work w .plus (smallWord w n).1 [true] (smallWord_len ..) hw
    change (smallWord w n).2+(evalBinary w .plus (smallWord w n).1 [true]).2+2≤_
    rw [Nat.succ_mul n]; omega

variable [DecidableEq X] [Fintype X]
def distanceFactor (w:ℕ) (a:Result X) (xs:List X) (nw:Word) (x y:X) :=
  let v:=treeDistance a xs x y; let d:=smallWord w v.1
  let m:=evalBinary w .plus nw d.1
  (m.1,v.2+d.2+m.2+3)
theorem distanceFactor_val (w:ℕ) (a:Result X) (xs:List X) (hv:∀u,u∈xs) (nw:Word) (e:value nw=Fintype.card X)
    (floor:2*Fintype.card X<2^w) (x y:X) :
    value (distanceFactor w a xs nw x y).1=Fintype.card X+rank a.test x y := by
  let d:=treeDistance a xs x y
  have v:d.1=rank a.test x y:=treeDistance_value a xs hv x y
  have c:=rank_cap a.test x y
  have z:=smallWord_val w d.1 (by omega)
  apply (evalBinary_value w .plus nw (smallWord w d.1).1 (by change value nw+value (smallWord w d.1).1<_; omega)).trans
  change value nw+value (smallWord w d.1).1=_; omega
def factorCost (n s w:ℕ) := distanceCharge n s+(1+n*(220*(w+2)^2+2))+220*(w+2)^2+3
theorem distanceFactor_work (w:ℕ) (hw:1≤w) (a:Result X) (xs:List X) (hv:∀u,u∈xs)
    (hl:xs.length=Fintype.card X) (nw:Word) (hn:nw.length≤w) (x y:X) :
    (distanceFactor w a xs nw x y).2≤factorCost (Fintype.card X) a.steps w := by
  let d:=treeDistance a xs x y
  have cost:d.2≤distanceCharge (Fintype.card X) a.steps:=treeDistance_work a xs hl x y
  have cap:d.1≤Fintype.card X := (treeDistance_value a xs hv x y).le.trans (rank_cap ..)
  have sw:=(smallWord_work w d.1 hw).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1)
  have op:=evalBinary_work w .plus nw (smallWord w d.1).1 hn (smallWord_len ..)
  change d.2+(smallWord w d.1).2+(evalBinary w .plus nw (smallWord w d.1).1).2+3≤_
  unfold factorCost; omega
def priceWords (w:ℕ) (f:J→Word×ℕ) : List (J×Word)→List (J×Word)×ℕ
  | [] => ([],1)
  | p::ps => let k:=f p.1; let q:=evalBinary w .times p.2 k.1; let t:=priceWords w f ps
             ((p.1,q.1)::t.1,k.2+q.2+t.2+4)
theorem priceWords_val (w:ℕ) (f:J→Word×ℕ) (ps:List (J×Word)) (cap:∀p∈ps,value p.2*value (f p.1).1<2^w) :
    (priceWords w f ps).1.map (fun p=>(p.1,value p.2))=ps.map (fun p=>(p.1,value p.2*value (f p.1).1)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h:=evalBinary_value w .times p.2 (f p.1).1 (cap p (List.mem_cons_self))
    simp only [priceWords,List.map_cons,h,ih (fun u hu=>cap u (List.mem_cons_of_mem _ hu)),meaning]
theorem priceWords_width (w:ℕ) (f:J→Word×ℕ) (ps:List (J×Word)) : ∀p∈(priceWords w f ps).1,p.2.length≤w := by
  induction ps with
  | nil => simp [priceWords]
  | cons p ps ih =>
    intro d hd; rcases List.mem_cons.mp hd with e|e
    · subst d; exact evalBinary_width w .times p.2 (f p.1).1
    exact ih d e
theorem priceWords_work (w c:ℕ) (f:J→Word×ℕ) (ps:List (J×Word))
    (hf:∀j,(f j).2≤c ∧ (f j).1.length≤w) (h:∀p∈ps,p.2.length≤w) :
    (priceWords w f ps).2≤1+ps.length*(c+220*(w+2)^2+4) := by
  induction ps with
  | nil => simp [priceWords]
  | cons p ps ih =>
    have IH:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu)); have F:=hf p.1
    have B:=evalBinary_work w .times p.2 (f p.1).1 (h p (List.mem_cons_self)) F.2
    change (f p.1).2+(evalBinary w .times p.2 (f p.1).1).2+(priceWords w f ps).2+4≤_
    rw [List.length_cons,Nat.succ_mul ps.length]; omega
def newBinaryPrices (w:ℕ) (a:Result X) (xs:List X) (src dst:J→X) (ps:List (J×Word)) :=
  let n:=smallWord w (Fintype.card X)
  let r:=priceWords w (fun j=>distanceFactor w a xs n.1 (dst j) (src j)) ps
  (r.1,n.2+r.2+3)
theorem newBinaryPrices_val (w:ℕ) (a:Result X) (xs:List X) (hv:∀u,u∈xs) (src dst:J→X) (ps:List (J×Word))
    (floor:2*Fintype.card X<2^w)
    (products:∀p∈ps,value p.2*(Fintype.card X+rank a.test (dst p.1) (src p.1))<2^w) :
    (newBinaryPrices w a xs src dst ps).1.map (fun p=>(p.1,value p.2))=
      (reprice a xs src dst (ps.map (fun p=>(p.1,value p.2)))).1 := by
  let n:=smallWord w (Fintype.card X); have e:value n.1=Fintype.card X :=smallWord_val _ _ (by omega)
  let f:=fun j=>distanceFactor w a xs n.1 (dst j) (src j)
  have fac (j:J) : value (f j).1=Fintype.card X+rank a.test (dst j) (src j) := distanceFactor_val w a xs hv n.1 e floor _ _
  have ok (p:J×Word) (hp:p∈ps) : value p.2*value (f p.1).1<2^w := by rw [fac p.1]; exact products p hp
  rw [newBinaryPrices,priceWords_val w f ps ok,reprice_value a xs hv,List.map_map]
  apply List.map_congr_left; intro p _; rw [fac p.1]; rfl
#print axioms distanceFactor_val
#print axioms distanceFactor_work
#print axioms priceWords_val
#print axioms priceWords_work
#print axioms newBinaryPrices_val
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

