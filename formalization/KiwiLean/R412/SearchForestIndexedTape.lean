import KiwiLean.R412.SearchForestActualIndex
import KiwiLean.R412.SearchForestTapeDeck
/-! Full preprocessing and arbitrary indexed read, starting from the finite
row-major adjacency-bit input. The read returns an actual allocated copy of
the original indexed tree. One polynomial bounds preparation plus reading. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
def querySide (h n:ℕ) := n+4*h+(Executable.stock h).shape.length+12
def queryUnit (h n:ℕ) := (querySide h n)^2
/-- Even the owner ordinal, which ranges over a polynomial of host-dependent
degree, fits the word budget charged for each linked-list/record operation. -/
theorem index_words {h n i j k:ℕ} (hi:i≤(Executable.stock h).shape.length) (hj:j≤(n+2)^(4*h))
    (hk:k≤(n+4*h)^2) : i<2^queryUnit h n ∧ j≤2^queryUnit h n ∧ k<2^queryUnit h n := by
  let B:=querySide h n
  have hs:(Executable.stock h).shape.length≤B:=by unfold B querySide;omega
  have hd:n+4*h≤B:=by unfold B querySide;omega
  have hn:n+2≤B:=by unfold B querySide;omega
  have hh:4*h≤B:=by unfold B querySide;omega
  have bp:1≤B:=by omega
  have hB:B≤B^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ bp
  have jp: j≤2^((n+2)*(4*h)) := by rw [pow_mul];exact hj.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  exact ⟨((hi.trans hs).trans hB).trans_lt Nat.lt_two_pow_self,
    jp.trans (Nat.pow_le_pow_right (by decide : 0<2) (show (n+2)*(4*h)≤B^2 by rw [pow_two];exact Nat.mul_le_mul hn hh)),
    (hk.trans (Nat.pow_le_pow_left hd 2)).trans_lt Nat.lt_two_pow_self⟩
theorem lookupToll_mono {i I j J k K p P t T:ℕ} (a:i≤I) (b:j≤J) (c:k≤K) (d:p≤P) (e:t≤T) :
    lookupToll i j k p t≤lookupToll I J K P T := by unfold lookupToll;gcongr
theorem lookupBudget (h:ℕ) : ∃K,∀(n m i j k p:ℕ),m≤n+4*h→i≤(Executable.stock h).shape.length→
    j≤(n+2)^(4*h)→k≤m^2→p≤4*h→lookupToll i j k p (treeCap m)*queryUnit h n≤(n+2)^K := by
  let S:=Executable.stock h
  have n:=VisitGrowth.self (id:ℕ→ℕ);have z:=n.add (VisitGrowth.const 2)
  have V:=n.add (VisitGrowth.const (4*h))
  have L:VisitGrowth id (fun i:ℕ=>Perturbation.levels i):=((VisitGrowth.const 2).mul n).clog _
  have tree:VisitGrowth id treeCap :=
    ((((VisitGrowth.const 2).mul ((VisitGrowth.const 6).mul L)).add (VisitGrowth.const 2)).mul n)
  obtain ⟨T,hT⟩:=tree
  let f {u:ℕ→ℕ} (a:VisitGrowth id u) := ((VisitGrowth.const 3).mul a).add (VisitGrowth.const 2)
  have g1:=(f (VisitGrowth.const S.shape.length)).add (f (z.pow (4*h)))
  have g2:=(g1.add (f (V.pow 2))).add (f (VisitGrowth.const (4*h)))
  have G:=(g2.add ((VisitGrowth.const 8).mul ((V.add (VisitGrowth.const 2)).pow T))).add (VisitGrowth.const 9)
  have Q:=((V.add (VisitGrowth.const S.shape.length)).add (VisitGrowth.const 12)).pow 2
  obtain ⟨K,hK⟩:=G.mul Q
  refine ⟨K,?_⟩; intro n m i j k p hm hi hj hk hp
  have t:treeCap m≤((n+4*h)+2)^T:=(hT m).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) T)
  have l:=lookupToll_mono hi hj (hk.trans (Nat.pow_le_pow_left hm 2)) hp t
  exact (Nat.mul_le_mul_right (queryUnit h n) l).trans (hK n)

theorem whole_tape_indexed_forest (h:ℕ) : ∃K:ℕ,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n)),
    bits.length=n^2→Represents (flatAdj bits) G→G.Connected→2≤n→
    let d:=tapeForestDeck h n bits o
    d.2≤(n+2)^K ∧ ∀(b:Shape h) (c:b.Clues (Fin n)) (i j k:ℕ),
      (Executable.stock h).shape[i]?=some b→
      (words o (List.finRange n) ((Executable.stock h).nodes b))[j]?=some c.1→
      k<Fintype.card (b.Points (X:=Fin n))^2→
      let q:=lookupForest d.1 i j k
      let ts:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=flatAdj bits) (xs:=List.finRange n) o
      ∃p, (writtenWords (List.finRange n) ((Executable.stock h).nodes b)).1[j]?=some p ∧ pegFun o p=c.1 ∧ q.1=some ⟨b,(p,member ts k)⟩ ∧ d.2+q.2*queryUnit h n≤(n+2)^K := by
  obtain ⟨A,hA⟩:=whole_tape_forest_deck h; obtain ⟨B,hB⟩:=lookupBudget h
  have Z:=(VisitGrowth.self (id:ℕ→ℕ)).add (VisitGrowth.const 2)
  obtain ⟨K,hK⟩:=(Z.pow A).add (Z.pow B)
  refine ⟨K,?_⟩; intro n bits o G L H hg hn
  let cells:=tapeCells n bits;let xs:=List.finRange n
  let d:=tapeForestDeck h n bits o
  have E:edgeVal (rowEdge cells.1)=flatAdj bits:=tapeCells_eq n bits
  have mem:=tapeCells_work n bits L.le
  have card: Fintype.card (Fin n)=n:=Fintype.card_fin n
  have prepare:d.2≤(n+2)^A:=(hA n bits o G L H hg hn).1
  refine ⟨prepare.trans ((Nat.le_add_right _ _).trans (hK n)),?_⟩
  intro b c i j k hi hj hk
  let m:=Fintype.card (b.Points (X:=Fin n));let q:=lookupForest d.1 i j k
  have H':Represents (edgeVal (rowEdge cells.1)) G:=E.symm ▸ H
  have len:cells.1.length≤Fintype.card (Fin n)^2:=by rw [card];exact mem.1.le
  obtain ⟨p,hw,hp,atP,qcost⟩:=actual_deck_lookup b cells.1 xs o G c i j k hi hj hk List.mem_finRange
    (List.nodup_finRange _) len H' hg (card.symm ▸ hn)
  have ms:m≤n+4*h:=by have M:=augmented_size b (Fin n);rw [card] at M;exact M
  have hpins:=((Executable.stock h).pins_len b).le.trans b.sizes.1
  have jl: j≤(n+2)^(4*h) := by
    obtain ⟨u,_⟩:=List.getElem?_eq_some_iff.mp hj
    rw [words_length,List.length_finRange] at u
    exact u.le.trans ((Nat.pow_le_pow_left (Nat.le_add_right n 2) _).trans (Nat.pow_le_pow_right (by omega) hpins))
  obtain ⟨u,_⟩:=List.getElem?_eq_some_iff.mp hi
  have cb:=hB n m i j k (Fintype.card b.Nodes) ms u.le jl hk.le b.sizes.1
  have pay:q.2*queryUnit h n≤(n+2)^B := (Nat.mul_le_mul_right _ qcost).trans cb
  refine ⟨p,hw,hp,?_,(Nat.add_le_add prepare pay).trans (hK n)⟩
  exact E ▸ atP
/-- The typed-coordinate form: every valid index is read, and its actual
stock words and shape need not be supplied or identified as hypotheses. -/
theorem every_tape_coordinate (h:ℕ) : ∃K:ℕ,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n)),
    bits.length=n^2→Represents (flatAdj bits) G→G.Connected→2≤n→
    let d:=tapeForestDeck h n bits o; let S:=Executable.stock h;let xs:=List.finRange n
    d.2≤(n+2)^K ∧ ∀i:Fin S.shape.length,
      let b:=S.shape[i.val];let owners:=words o xs (S.nodes b)
      ∀(j:Fin owners.length) (u v:b.Seams→Fin n) (k:Fin (Fintype.card (b.Points (X:=Fin n))^2)),
      let c:b.Clues (Fin n):=(owners[j.val],u,v)
      let q:=lookupForest d.1 i.val j.val k.val
      let ts:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=flatAdj bits) (xs:=xs) o
      ∃p, (writtenWords xs (S.nodes b)).1[j.val]?=some p ∧ pegFun o p=c.1 ∧ q.1=some ⟨b,(p,member ts k.val)⟩ ∧ d.2+q.2*queryUnit h n≤(n+2)^K := by
  obtain ⟨K,hK⟩:=whole_tape_indexed_forest h
  refine ⟨K,?_⟩; intro n bits o G L H hg hn
  have packet:=hK n bits o G L H hg hn
  refine ⟨packet.1,?_⟩; intro i b owners j u v k
  let c:b.Clues (Fin n):=(owners[j.val],u,v)
  exact packet.2 b c i.val j.val k.val (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem j.isLt) k.isLt
#print axioms every_tape_coordinate
#print axioms index_words
#print axioms lookupBudget
#print axioms whole_tape_indexed_forest
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

