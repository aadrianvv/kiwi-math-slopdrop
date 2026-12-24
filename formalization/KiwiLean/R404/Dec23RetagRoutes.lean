import KiwiLean.R404.Dec23PairCut
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

def retag {V:Type*}{E:V→V→Prop}{A B U W:Set V}(P:Track (gated E U) (A∩U) (B∩U))
    (ok:P.used⊆W):Track (gated E W) (A∩W) (B∩W):={
  len:=P.len,site:=P.site
  first:=⟨P.first.1,ok ⟨0,Nat.zero_le _,rfl⟩⟩
  last:=⟨P.last.1,ok ⟨_,le_rfl,rfl⟩⟩
  step:=by
    intro j h
    rcases P.step j h with eq|e
    · exact Or.inl eq
    · exact Or.inr ⟨ok ⟨j,h.le,rfl⟩,ok ⟨j+1,h,rfl⟩,e.2.2⟩ }

theorem avoid_iff_one {V:Type*}{E:V→V→Prop}{A B U:Set V}(Z:Finset V):
    avoidTrack E A B U Z ↔ Packs 1 (gated E (U\(Z:Set V))) (A∩(U\(Z:Set V))) (B∩(U\(Z:Set V))):=by
  constructor
  · rintro ⟨P,avoid⟩
    refine ⟨fun _=>retag P (fun x hx=>⟨used_open P hx,fun hz=>Set.disjoint_left.mp avoid hx hz⟩),?_⟩
    intro i j ne;exact (ne (Subsingleton.elim _ _)).elim
  · rintro ⟨P,_⟩
    let Q:=P 0
    refine ⟨retag Q (fun x hx=>(used_open Q hx).1),?_⟩
    exact Set.disjoint_left.mpr fun x hx hz=>(used_open Q hx).2 hz

#print axioms avoid_iff_one
end KiwiLean.R404.VertexMenger