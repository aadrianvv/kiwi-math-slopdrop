import KiwiLean.R412.SearchTapePredecessor
import KiwiLean.R412.SearchTapeMarkLoad
import KiwiLean.R412.SearchTapeAffine
import KiwiLean.R412.RetainedLoad

/-! Full retained interval coordinate, evaluated even on an arbitrary
signed candidate. The original implementation sums distinct rational
cells, not the multiset of coincident label endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold
variable {I : Type}

def keptCell (grid : List Fraction) (a B : Fraction) (rows : List (I×MarkRecord)) (x t : Fraction) :=
  let v:=markLoad t rows;let c:=leQ v.1 B
  if c.1 then
    let p:=predWord grid a t;let u:=lowQ x t;let z:=lowQ x p.1;let r:=minusQ u.1 z.1
    (r.1,v.2+c.2+p.2+u.2+z.2+r.2+8)
  else (zeroTape,v.2+c.2+3)

theorem lowQ_holds {a b : Fraction} (P:Fraction→Prop) (av:a.valid) (bv:b.valid)
    (A:P a) (B:P b) : P (lowQ a b).1 :=
  ((lowQ_read av bv).2).elim (fun h=>by rw [h];exact A) (fun h=>by rw [h];exact B)

theorem mesh_holds (rows : List (I×MarkRecord)) (a b : Fraction) (P:Fraction→Prop) (B:P b)
    (E:∀p∈rows,P p.2.lo ∧ P p.2.hi) :
    ∀z∈(markGrid a b (rows.map Prod.snd)).1,P z := by
  let e:=(endpoints (rows.map Prod.snd)).1
  let f:=(filterWire (betweenQ a b) e).1
  intro z hz
  change z∈(uniqueQ (b::f)).1 at hz
  rcases List.mem_cons.mp (uniqueQ_subset _ _ hz) with h|h
  · exact h ▸ B
  rw [show f=e.filter _ from filterWire_eq ..,List.mem_filter] at h
  exact endpoints_prop _ P (fun m hm=>by
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm;exact E p hp) _ h.1

theorem keptCell_read {rows : List (I×MarkRecord)} {D:Marking I ℚ} (H:MarkInputs rows D)
    {grid:List Fraction} {S:Finset ℚ} (E:∀q,q∈grid.map Fraction.read ↔ q∈S) (G:∀z∈grid,z.valid)
    (a B x t : Fraction) (av:a.valid) (bv:B.valid) (xv:x.valid) (tv:t.valid) :
    CertifiedTape (keptCell grid a B rows x t).1 ∧
      (keptCell grid a B rows x t).1.read=cell S a.read B.read D.load t.read x.read := by
  let v:=markLoad t rows;let p:=predWord grid a t
  obtain ⟨V,Z⟩:=markLoad_read H t tv
  obtain ⟨mem,eq⟩:=predWord_spec E av tv G
  have P:p.1.valid := (List.mem_cons.mp mem).elim (fun h=>h ▸ av) (G p.1)
  have OK:=leQ_read V.1 bv
  by_cases c:(leQ v.1 B).1=true
  · have C : D.load t.read≤B.read := Z ▸ OK.mp c
    have J:(keptCell grid a B rows x t).1=(minusQ (lowQ x t).1 (lowQ x p.1).1).1:=by
      unfold keptCell;dsimp only;rw [ite_eq_left c]
    rw [J]
    refine ⟨certified_plus ..,?_⟩
    rw [minusQ_read (a:=(lowQ x t).1) (b:=(lowQ x p.1).1) (lowQ_holds Fraction.valid xv tv xv tv)
      (lowQ_holds Fraction.valid xv P xv P),(lowQ_read xv tv).1,(lowQ_read xv P).1,eq,cell,ite_eq_left C]
    rfl
  have C : ¬ D.load t.read≤B.read := fun h=>c (OK.mpr (Z ▸ h))
  unfold keptCell;dsimp only;rw [ite_eq_right c,cell,ite_eq_right C]
  exact ⟨certified_bits 0,zeroTape_ok.1⟩

def retainedWord (rows : List (I×MarkRecord)) (a b B x : Fraction) :=
  let g:=markGrid a b (rows.map Prod.snd)
  let s:=sumValues (keptCell g.1 a B rows x) g.1
  (s.1,1+2*rows.length+g.2+s.2+3)

def profileWord (rows : List (I×MarkRecord)) (a b B s x : Fraction) :=
  let q:=retainedWord rows a b B x;let r:=mulQ s q.1
  (r.1,q.2+r.2+3)

theorem retainedWord_read {rows : List (I×MarkRecord)} {D : Marking I ℚ} (H:MarkInputs rows D)
    (a b B x : Fraction) (av:a.valid) (bv:b.valid) (Bv:B.valid) (xv:x.valid) :
    CertifiedTape (retainedWord rows a b B x).1 ∧ (retainedWord rows a b B x).1.read=D.trim a.read b.read B.read x.read := by
  let g:=(markGrid a b (rows.map Prod.snd)).1
  let S:=D.grid a.read b.read
  obtain ⟨nd,E⟩:=mesh_read H av bv
  have G (z) (hz:z∈g) : z.valid:=mesh_holds rows a b Fraction.valid bv
    (fun p hp=>⟨(H.records p hp).1.1,(H.records p hp).1.2.1⟩) z hz
  let f (z:ℚ):=cell S a.read B.read D.load z x.read
  have J (t) (ht:t∈g) := keptCell_read H E G a B x t av Bv xv (G t ht)
  obtain ⟨V,Q⟩:=sumValues_valid (keptCell g a B rows x) g (fun t ht=>(J t ht).1.1)
  have eq : g.map (fun t=>(keptCell g a B rows x t).1.read)=(g.map Fraction.read).map f := by
    rw [List.map_map];apply List.map_congr_left;intro t ht;exact (J t ht).2
  have set : (g.map Fraction.read).toFinset=S := by ext z;simpa using E z
  have sums:=orderedSum (g.map Fraction.read) nd f
  rw [set] at sums
  change CertifiedTape (sumValues (keptCell g a B rows x) g).1 ∧ _
  refine ⟨V,?_⟩
  change (sumValues (keptCell g a B rows x) g).1.read=_
  exact Q.trans ((congrArg List.sum eq).trans sums)

theorem profileWord_read {rows : List (I×MarkRecord)} {D:Marking I ℚ} (H:MarkInputs rows D)
    (a b B s x:Fraction) (av:a.valid) (bv:b.valid) (Bv:B.valid) (xv:x.valid) :
    (profileWord rows a b B s x).1.read=D.profile a.read b.read B.read s.read x.read := by
  let q:=retainedWord rows a b B x
  have v:q.1.read=D.trim a.read b.read B.read x.read:=(retainedWord_read H a b B x av bv Bv xv).2
  exact (mulQ_read s q.1).trans (congrArg (fun z:ℚ=>s.read*z) v)

#print axioms keptCell_read
#print axioms retainedWord_read
#print axioms profileWord_read
end KiwiLean.R412.BitWork
