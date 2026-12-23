import KiwiLean.R412.SearchForestSerialIndex
/-! Full low-stretch preprocessing endpoint on an ordinary bit input. The
output is in the exact original finite-candidate order and contains an
allocated copy of *every* original ordered tree for *every* candidate.
Even the price of reading all copies is included in one host-only power. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
def fullTape (h n:ℕ) (bits:List Bool) (o:Fin n) :=
  let d:=tapeForestDeck h n bits o;let s:=storedSerial h (List.finRange n)
  let t:=wholeList (rowRead d.1) s.1
  (t.1,d.2+s.2+t.2*(serialUnit h n+queryUnit h n)+8)

private theorem whole_names {A B C:Type} (f:A→B×ℕ) (g:A→C) (xs:List A) :
    (wholeList f xs).1.map (fun p=>g p.1)=xs.map g := by
  rw [wholeList_val,List.map_map];rfl

private theorem whole_values {A B:Type} (f:A→B×ℕ) (g:A→B) (xs:List A) (q:∀x∈xs,(f x).1=g x) :
    ∀ z∈(wholeList f xs).1,z.2=g z.1 := by
  intro z hz;rw [wholeList_val] at hz
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz;exact q x hx

set_option maxHeartbeats 600000 in
theorem all_serial_tree_records (h:ℕ) : ∃L:ℕ,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n)),
    bits.length=n^2→Represents (flatAdj bits) G→G.Connected→2≤n→
    let a:=fullTape h n bits o;let xs:=List.finRange n
    a.2≤(n+2)^L ∧ a.1.map (fun p=>serialMean o p.1)=(Executable.stock h).serial o xs ∧
    ∀z∈a.1, z.2=rowExpected (flatAdj bits) xs o z.1 := by
  obtain ⟨K,hK⟩:=true_serial_reads h;obtain ⟨D,hD⟩:=whole_tape_forest_deck h;obtain ⟨C,hC⟩:=storedSerial_budget h
  have n:=VisitGrowth.self (id:ℕ→ℕ);have Z:=n.add (VisitGrowth.const 2);let S:=Executable.stock h
  have SC:=VisitGrowth.const (r:=(id:ℕ→ℕ)) S.shape.length
  have Q:VisitGrowth id (queryUnit h):=((((n.add (VisitGrowth.const (4*h))).add SC).add (VisitGrowth.const 12)).pow 2)
  have U:VisitGrowth id (serialUnit h):=((((((VisitGrowth.const 4).mul n).add (VisitGrowth.const (4*h))).add SC).add (VisitGrowth.const 16)).pow 2)
  have A:=(VisitGrowth.const 1).add ((Z.pow (degree h)).mul ((Z.pow K).add (VisitGrowth.const 4)))
  obtain ⟨L,hL⟩:=((((Z.pow D).add (Z.pow C)).add (A.mul (U.add Q))).add (VisitGrowth.const 8))
  refine ⟨L,?_⟩;intro n bits o G len H hg hn
  let xs:=List.finRange n;let d:=tapeForestDeck h n bits o;let s:=storedSerial h xs
  let t:=wholeList (rowRead d.1) s.1
  have dx:d.2≤(n+2)^D:=(hD n bits o G len H hg hn).1
  have hx:xs.length=Fintype.card (Fin n):=by simp [xs]
  have sx:s.2≤(n+2)^C:=by simpa only [Fintype.card_fin] using hC xs hx
  have names:s.1.map (serialMean o)=S.serial o xs:=rawSerial_eq _ _ _
  have sl:s.1.length≤(n+2)^(degree h) := by
    have e:=congrArg List.length names;rw [List.length_map] at e;rw [e]
    simpa only [Fintype.card_fin] using Executable.serial_polynomial h o xs hx
  have point:=hK n bits o G len H hg hn
  have a:=wholeList_work (rowRead d.1) s.1 ((n+2)^K) (fun z hz=>(point z hz).2)
  have tc:t.2≤1+(n+2)^(degree h)*((n+2)^K+4):=a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ sl) 1)
  refine ⟨?_,?_,?_⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add dx sx) (Nat.mul_le_mul_right (serialUnit h n+queryUnit h n) tc)) 8).trans (hL n)
  · exact (whole_names (rowRead d.1) (serialMean o) s.1).trans names
  · exact whole_values (rowRead d.1) (rowExpected (flatAdj bits) xs o) s.1 (fun z hz=>(point z hz).1)
#print axioms all_serial_tree_records
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

