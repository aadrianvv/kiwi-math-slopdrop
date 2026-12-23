import KiwiLean.R412.SearchMetadataBoardPrice
import KiwiLean.R412.SearchMetadataBoardBind
import KiwiLean.R412.SearchMetadataBoardExtrema
/-! Compute the live profile minimum, suppression bit and true joint path
objective from the frozen chart. The outer route is shared by every
direction before the inner maximum. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork Bump.Exact ForestMeter
variable {X L E J:Type} (Z:Board X L E) (get:X→X→Records X L E×ℕ)
def profileRead (get:X→X→Records X L E×ℕ) (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (x y:X) :=
  let v:=get x y;let t:=extreme false zeroWord (splitPrice d b) v.1;(t.1,v.2+t.2+3)
def oneBlock (d:E→X→X→Fraction×ℕ) (lam:Fraction×ℕ) (p:Entry X L E) :=
  let t:=priceTape d p.2.1;let q:=leQ t.1 lam.1
  (p.2.2&&q.1,t.2+lam.2+q.2+4)
def blockRead (get:X→X→Records X L E×ℕ) (xs:List X) (d:E→X→X→Fraction×ℕ) (lam:Fraction×ℕ) (x:X) :=
  anyQ (fun y=>let rows:=get x y;let v:=anyQ (oneBlock d lam) rows.1;(v.1,rows.2+v.2+3)) xs
def vectorPrice (js:List J) (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (p:Entry X L E) :=
  extreme true zeroWord (fun i=>splitPrice (d i) b p) js
def jointRead (get:X→X→Records X L E×ℕ) (js:List J) (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ)
    (old:X→X→Fraction×ℕ) (x y:X) :=
  let q:=get x y;let v:=extreme false zeroWord (vectorPrice js d b) q.1
  let a:=old x y;let f:=highQ a.1 v.1;(f.1,q.2+v.2+a.2+f.2+5)
theorem profileRead_spec (M:Models Z get) (d:E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (x y:X)
    (w c:ℕ) (V:∀e a z,(d e a z).1.valid ∧ (d e a z).1.width≤w ∧ (d e a z).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) :
    (profileRead get d b x y).1.read=Z.profile (fun e a z=>(d e a z).1.read) b.1.read x y := by
  apply lowRows (get x y).1 Prod.fst (Z.routes x y) _ _ (M.keys x y)
  intro p hp
  have P:=splitPrice_spec d b p w c V B C
  exact ⟨P.1,P.2.1.trans (congrArg (fun z=>Board.price z _ / b.1.read) (M.pieces x y p hp))⟩
theorem blockRead_spec [Fintype X] (M:Models Z get) (xs:List X) (H:∀u,u∈xs) (d:E→X→X→Fraction×ℕ)
    (lam:Fraction×ℕ) (L0:lam.1.valid) (w c:ℕ)
    (V:∀e a z,(d e a z).1.valid ∧ (d e a z).1.width≤w ∧ (d e a z).2≤c) (x:X) :
    (blockRead get xs d lam x).1=true ↔ x∈Z.mask (fun e a z=>(d e a z).1.read) lam.1.read := by
  simp only [blockRead,anyQ_iff,H,true_and,Board.mask,Finset.mem_filter,Finset.mem_univ,oneBlock,Bool.and_eq_true]
  apply exists_congr;intro y
  constructor
  · rintro ⟨p,hp,ht,le⟩
    have key:=(M.keys x y p.1).2 ⟨p,hp,rfl⟩
    have P:=(priceTape_spec d p.2.1 w c V).1
    rw [M.pieces x y p hp] at P
    exact ⟨p.1,key,P ▸ (leQ_read (priceTape_valid d p.2.1 (fun e a z=>(V e a z).1)) L0).1 le,
      (M.trigger x y p hp) ▸ ht⟩
  · rintro ⟨q,hq,le,ht⟩
    obtain ⟨p,hp,rfl⟩:=(M.keys x y q).1 hq
    have P:=(priceTape_spec d p.2.1 w c V).1
    rw [M.pieces x y p hp] at P
    exact ⟨p,hp,(M.trigger x y p hp).symm ▸ ht,
      (leQ_read (priceTape_valid d p.2.1 (fun e a z=>(V e a z).1)) L0).2 (P.symm ▸ le)⟩
theorem jointRead_spec [Fintype J] [Nonempty J] (M:Models Z get) (js:List J) (H:∀j,j∈js)
    (d:J→E→X→X→Fraction×ℕ) (b:Fraction×ℕ) (old:X→X→Fraction×ℕ) (x y:X) (w c:ℕ)
    (V:∀j e a z,(d j e a z).1.valid ∧ (d j e a z).1.width≤w ∧ (d j e a z).2≤c)
    (B:b.1.width≤w) (C:b.2≤c) (O:(old x y).1.valid) :
    (jointRead get js d b old x y).1.read=Z.joint (fun j e a z=>(d j e a z).1.read) b.1.read
      (fun a z=>(old a z).1.read) x y := by
  let u:=fun j e a z=>(d j e a z).1.read
  let p:=vectorPrice js d b
  have V0 (v:Entry X L E): (p v).1.valid:=extreme_holds true zeroWord _ js Fraction.valid
    (certified_bits 0).1 (fun j _=>let q:=(splitPrice_spec (d j) b v w c (V j) B C).1;⟨q,q⟩)
  have V1 (v:Entry X L E) (mem:v∈(get x y).1): (p v).1.read=Board.largest u b.1.read (Z.parts x y v.1) := by
    apply highAll js H
    intro j
    have Q:=splitPrice_spec (d j) b v w c (V j) B C
    exact ⟨Q.1,Q.2.1.trans (congrArg (fun a=>Board.price a _ / b.1.read) (M.pieces x y v mem))⟩
  have z:=lowRows (get x y).1 Prod.fst (Z.routes x y) p _ (M.keys x y) (fun v mem=>⟨V0 v,V1 v mem⟩)
  have F:(extreme false zeroWord p (get x y).1).1.valid:=
    extreme_holds false _ _ _ Fraction.valid (certified_bits 0).1 (fun v _=>⟨V0 v,V0 v⟩)
  exact (highQ_read O F).1.trans (congrArg (max (old x y).1.read) z)
#print axioms profileRead_spec
#print axioms blockRead_spec
#print axioms jointRead_spec
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
