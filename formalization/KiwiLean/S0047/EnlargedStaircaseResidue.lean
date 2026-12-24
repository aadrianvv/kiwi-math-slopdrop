import KiwiLean.S0047.EnlargedReservedLiteral
import KiwiLean.S0047.StaircaseCyclicInduction
import OAI.RepresentationTheory.UniversalSquare.Specht.ZeroColumns

/-! Recover the genuine bottom staircase shape from *the returned integer
packing*. Its columns are the unused capacities, with the three/two
reservations restored in the same positions and the skipped column restored
minus the parity token. It is not a second choice of a small diagram. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Finset
open scoped BigOperators

def dummyLoads {D:ℕ} (L:List (ℕ×ℕ)) (V:Fin L.length→Finset (Fin D)) :=
  List.ofFn fun i=>residual L i-(V i).card

def restoreBottom (δ:ℕ) : List ℕ→List ℕ
 | x::y::xs=>(x+3)::(y+2)::δ::xs
 | l=>l

lemma restored_regular (k δ:ℕ) (l:List ℕ) (len:2≤l.length) :
    Cut.RegularCyclicShape k (columnShape (restoreBottom δ l)) ∧
    (columnShape (restoreBottom δ l)).card=l.sum+5+δ:=by
  rcases l with _|⟨x,l⟩
  · simp at len
  rcases l with _|⟨y,l⟩
  · simp at len
  let L:=(x+3)::(y+2)::δ::l
  have two:2≤(columnShape L).rowLen 1:=by
    simp only [L,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have third:0<(columnShape L).rowLen 2:=by
    simp only [L,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have first:= (columnShape L).rowLen_anti 0 1 (by decide)
  refine ⟨⟨YoungDiagram.mem_iff_lt_rowLen.mpr third,YoungDiagram.mem_iff_lt_rowLen.mpr (by change 1<(columnShape L).rowLen 0;omega),
    Or.inl (YoungDiagram.mem_iff_lt_rowLen.mpr two)⟩,?_⟩
  simp only [columnShape_card, restoreBottom,List.sum_cons];omega

theorem actual_dummy_shape {k D B z o:ℕ} (L:List (ℕ×ℕ)) (V:Fin L.length→Finset (Fin D))
    (two:2≤L.length) (sat:∀i∈occupied L,(V i).card=residual L i)
    (budget:(∑i:Fin L.length,(residual L i-(V i).card))=B) (mass:B+5+z=(staircase k).card+o)
    (enough:o≤z) :
    let l:=dummyLoads L V;let τ:=columnShape (restoreBottom (z-o) l)
    τ.card=(staircase k).card ∧ Cut.RegularCyclicShape k τ ∧
    ∀i:Fin L.length,0<(L.get i).2→ residual L i-(V i).card=0 :=by
  let l:=dummyLoads L V
  have len:l.length=L.length:=List.length_ofFn
  have S:l.sum=B:=by simpa only [l,dummyLoads,List.sum_ofFn] using budget
  obtain ⟨reg,sz⟩:=restored_regular k (z-o) l (len ▸ two)
  refine ⟨by change (columnShape (restoreBottom (z-o) l)).card=(staircase k).card;omega,reg,?_⟩
  intro i hi
  have mem':i∈occupied L:=by simpa [occupied] using (Nat.ne_of_gt hi)
  rw [sat i mem',Nat.sub_self]

#print axioms actual_dummy_shape
end
end KiwiLean.S0047.ShortTail.Greedy
