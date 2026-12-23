import KiwiLean.R412.SearchForestAllPrepared
import KiwiLean.R412.SearchForestPegWords

/-! Address-table implementation of the augmentation in every guessed row.
Neither source adjacency nor the guessed peg owner is an uncharged oracle. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {X N:Type} [DecidableEq X] [DecidableEq N]

def hairProbe (rows:List ((X×X)×Bool)) (pegs:List (N×X)) (o:X) : EdgeQ (X⊕N)
  | .inl x,.inl y => let q:=rowEdge rows x y; (q.1,q.2+3)
  | .inl x,.inr a | .inr a,.inl x => let q:=pegRead o a pegs; (decide (x=q.1),q.2+4)
  | .inr _,.inr _ => (false,3)
theorem hairProbe_work (rows:List ((X×X)×Bool)) (pegs:List (N×X)) (o:X) (m:ℕ)
    (hr:rows.length≤m^2) (hp:pegs.length≤m) (a d:X⊕N) :
    (hairProbe rows pegs o a d).2≤4*m^2+5*m+12 := by
  rcases a with x|a <;> rcases d with y|d
  · have h:=rowEdge_charge rows x y; change (rowEdge rows x y).2+3≤_; omega
  · have h:=pegRead_work o d pegs; change (pegRead o d pegs).2+4≤_; omega
  · have h:=pegRead_work o a pegs; change (pegRead o a pegs).2+4≤_; omega
  change 3≤_; omega

variable {h:ℕ}
def recordedPegs (b:Shape h) (c:b.Clues X) := (Executable.rawNodes b).map fun a=>(a,c.1 a)
omit [DecidableEq X] in
theorem recordedPegs_length (b:Shape h) (c:b.Clues X) : (recordedPegs b c).length=Fintype.card b.Nodes := by
  rw [recordedPegs,List.length_map]
  exact listing_size _ (Executable.rawNodes_complete b) (rawNodes_unique b)
omit [DecidableEq X] in
theorem recordedPegs_read (b:Shape h) (c:b.Clues X) (o:X) (a:b.Nodes) :
    (pegRead o a (recordedPegs b c)).1=c.1 a := pegRead_on o c.1 _ a (Executable.rawNodes_complete b a)
theorem hairProbe_actual (b:Shape h) (c:b.Clues X) (o:X) (rows:List ((X×X)×Bool)) (pegs:List (b.Nodes×X))
    (owners:∀a,(pegRead o a pegs).1=c.1 a) :
    edgeVal (hairProbe rows pegs o)=b.augmented (edgeVal (rowEdge rows)) c := by
  funext a d; rcases a with x|a <;> rcases d with y|d <;> simp [edgeVal,hairProbe,Shape.augmented,owners]

variable [Fintype X]
def rawRowForest (b:Shape h) (rows:List ((X×X)×Bool)) (pegs:List (b.Nodes×X)) (xs:List X) (o:X) :=
  let m:=Fintype.card (b.Points (X:=X))
  graphForest (hairProbe rows pegs o) (4*m^2+5*m+12) (b.points xs) (.inl o)
theorem all_scanned_prepared_rows (h:ℕ) : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (ps:List (b.Nodes×X)) (xs:List X) (o:X) (G:SimpleGraph X) (c:b.Clues X),
    (∀x,x∈xs)→xs.Nodup → rows.length≤Fintype.card X^2→ps.length≤Fintype.card b.Nodes→
    (∀a,(pegRead o a ps).1=c.1 a)→Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    let a:=rawRowForest b rows ps xs o
    a.1=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o ∧
    a.2≤(Fintype.card X+2)^K := by
  have hnG:=VisitGrowth.self (id:ℕ→ℕ)
  obtain ⟨k,hk⟩:=total_growth hnG ((((VisitGrowth.const 4).mul (hnG.pow 2)).add ((VisitGrowth.const 5).mul hnG)).add (VisitGrowth.const 12))
  refine ⟨(4*h+2)*k,?_⟩
  intro X _ _ b rows ps xs o G c hv hx hrows hps owners H hg hn
  let m:=Fintype.card (b.Points (X:=X))
  have hm:m=Fintype.card X+Fintype.card b.Nodes := Fintype.card_sum
  have hsize:Fintype.card X≤m := by omega
  have hn':2≤m:=by omega
  have hq:=hairProbe_actual b c o rows ps owners
  have hh:Represents (edgeVal (hairProbe rows ps o)) (Hair.graph G c.1) := by
    rw [hq]; exact every_augmented b _ G H c
  have ework:=hairProbe_work rows ps o m (hrows.trans (Nat.pow_le_pow_left hsize 2)) (hps.trans (by omega))
  have ha:=graphForest_val (hairProbe rows ps o) (4*m^2+5*m+12) (b.points xs) (b.points_complete hv) (points_unique b xs hx) (.inl o)
  have hc:=graphForest_work (hairProbe rows ps o) _ ework (b.points xs) (b.points_complete hv)
    (listing_size _ (b.points_complete hv) (points_unique b xs hx)) (points_unique b xs hx) (.inl o) hh (Hair.connected G c.1 hg) hn'
  refine ⟨ha.trans (by rw [hq]; rfl),?_⟩
  have hm':m+2≤(Fintype.card X+2)^(4*h+2) :=
    (Nat.add_le_add_right (augmented_size b X) 2).trans (add_independent_size _ _)
  rw [pow_mul]
  exact (hc.trans (hk m)).trans (Nat.pow_le_pow_left hm' k)
/-- Actual list-backed owner words: no accessor hypothesis in this row theorem. -/
theorem every_emitted_peg_word (h:ℕ) : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X) (ps:List (b.Nodes×X))
    (u v:b.Seams→X), ps∈(writtenWords xs ((Executable.stock h).nodes b)).1 →
    (∀x,x∈xs)→xs.Nodup → rows.length≤Fintype.card X^2→
    Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    let a:=rawRowForest b rows ps xs o; let c:b.Clues X:=(pegFun o ps,u,v)
    a.1=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o ∧
    a.2≤(Fintype.card X+2)^K := by
  obtain ⟨K,hK⟩:=all_scanned_prepared_rows h
  obtain ⟨_,howner⟩:=compiled_owner_words h
  refine ⟨K,?_⟩
  intro X _ _ b rows xs o G ps u v hp hv hx hl H hg hn
  have hc:=((howner b o xs).2.2 ps hp).le
  exact hK b rows ps xs o G (pegFun o ps,u,v) hv hx hl hc (fun _=>rfl) H hg hn

/-- Each incumbent owner, with its dependent shape fixed, has a concrete,
already-emitted peg record; it is not guessed or optimized subsequently. -/
theorem existing_owner_record {X:Type} (b:Shape h) (o:X) (xs:List X) (f:b.Nodes→X)
    (hf:f∈words o xs ((Executable.stock h).nodes b)) :
    ∃ps∈(writtenWords xs ((Executable.stock h).nodes b)).1, pegFun o ps=f := by
  rw [←writtenWords_read o xs ((Executable.stock h).nodes b)] at hf
  exact List.mem_map.mp hf
#print axioms every_emitted_peg_word
#print axioms existing_owner_record
#print axioms hairProbe_work
#print axioms recordedPegs_read
#print axioms all_scanned_prepared_rows
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

