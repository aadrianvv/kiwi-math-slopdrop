import KiwiLean.R412.SearchFinsetWire
/-! Compute the minimum of a finite value-labelled table with general
(possibly repeated) physical records and a surjection to the semantic keys.
The empty-table zero is never included as a competitor in a nonempty row. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.BoardMeter
open BitWork
variable {A B:Type}
def zeroWord (_:Unit) : Fraction×ℕ := (zeroTape,1)
theorem lowRows (ls:List A) (tag:A→B) (S:Finset B) (F:A→Fraction×ℕ) (Q:B→ℚ)
    (H:∀b,b∈S ↔ ∃a∈ls,tag a=b) (V:∀a∈ls,(F a).1.valid ∧ (F a).1.read=Q (tag a)) :
    (extreme false zeroWord F ls).1.read=if h:S.Nonempty then S.inf' h Q else 0 := by
  classical
  cases ls with
  | nil=>
    have h:¬S.Nonempty:=by rintro ⟨i,hi⟩;simpa only [List.not_mem_nil,false_and,exists_false] using (H i).mp hi
    rw [dif_neg h];exact zeroTape_ok.1
  | cons a r=>
    have seen (u:A) (m:u∈a::r):tag u∈S:=(H _).2 ⟨u,m,rfl⟩
    have nonempty:S.Nonempty:=⟨tag a,seen a List.mem_cons_self⟩
    rw [dif_pos nonempty]
    obtain ⟨u,hu,vu,lo⟩:=extreme_nonempty false zeroWord F a r (fun z hz=>(V z hz).1)
    apply le_antisymm
    · apply Finset.le_inf';intro p hp
      obtain ⟨q,hq,rfl⟩:=(H p).1 hp
      exact (lo q hq).trans_eq (V q hq).2
    · rw [vu,(V u hu).2];exact Finset.inf'_le Q (seen u hu)
theorem highAll [Fintype B] [Nonempty B] (js:List B) (J:∀j,j∈js) (f:B→Fraction×ℕ) (q:B→ℚ)
    (V:∀j,(f j).1.valid ∧ (f j).1.read=q j) :
    (extreme true zeroWord f js).1.read=Finset.univ.sup' Finset.univ_nonempty q := by
  have E:=extreme_high (S:=Finset.univ) zeroWord f js (fun j=>⟨fun _=>Finset.mem_univ _,fun _=>J _⟩)
    (fun j _=>(V j).1)
  have D:(fun i=>(f i).1.read)=q:=funext (fun j=>(V j).2)
  simpa only [D,dif_pos Finset.univ_nonempty] using E
theorem extreme_fits (h:Bool) (f:A→Fraction×ℕ) (l:List A) (W:ℕ)
    (Z:zeroTape.width≤W) (F:∀x∈l,(f x).1.valid ∧ (f x).1.width≤W):
    (extreme h zeroWord f l).1.valid ∧ (extreme h zeroWord f l).1.width≤W :=
  ⟨extreme_holds h _ _ l Fraction.valid (certified_bits 0).1 (fun i hi=>⟨(F i hi).1,(F i hi).1⟩),
   extreme_holds h _ _ l (fun z=>z.width≤W) Z F⟩
#print axioms lowRows
#print axioms highAll
end KiwiLean.R412.Routing.Diagram.Search.BoardMeter
