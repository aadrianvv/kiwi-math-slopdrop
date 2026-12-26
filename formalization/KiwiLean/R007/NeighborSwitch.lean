import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic
/-! Transfer one actual edge from an overfull vertex to an underfull
vertex. The common neighbour keeps its degree and the graph stays simple. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
def pairEnds (x y a b:V):Prop := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
omit [Fintype V] in
theorem pairEnds_swap (x y a b:V):pairEnds x y a b ↔ pairEnds y x a b := by
  unfold pairEnds; tauto
def shiftEdge (G:SimpleGraph V)(a b t:V)(bt:b≠t) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ ¬pairEnds x y a t) ∨ pairEnds x y b t
  symm := ⟨by
    intro x y h
    rcases h with ⟨e,n⟩ | e
    · exact Or.inl ⟨e.symm,fun q=>n ((pairEnds_swap y x _ _).mp q)⟩
    · exact Or.inr ((pairEnds_swap x y _ _).mp e)⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨e,_⟩ | ⟨e,f⟩ | ⟨e,f⟩
    · exact G.loopless.irrefl x e
    · exact bt (e.symm.trans f)
    · exact bt (f.symm.trans e)⟩
theorem high_has_free (G:SimpleGraph V)(a b:V)(gap:G.degree b+2≤G.degree a):
    ∃t,t≠b ∧ G.Adj a t ∧ ¬G.Adj b t := by
  by_contra! h
  have E:G.neighborFinset a⊆insert b (G.neighborFinset b) := by
    intro x hx
    by_cases q:x=b
    · simp [q]
    · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (h x q ((G.mem_neighborFinset _ _).mp hx)))
  have S:=card_le_card E
  have U:=Finset.card_insert_le b (G.neighborFinset b)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at S U
  omega
theorem shiftEdge_neighbours (G:SimpleGraph V)(a b t:V)(ab:a≠b)(at':a≠t)(bt:b≠t):
    let K:=shiftEdge G a b t bt
    K.neighborFinset a=(G.neighborFinset a).erase t ∧
    K.neighborFinset b=insert t (G.neighborFinset b) ∧
    K.neighborFinset t=insert b ((G.neighborFinset t).erase a) ∧
    ∀x,x≠a→x≠b→x≠t→K.neighborFinset x=G.neighborFinset x := by
  dsimp only
  constructor
  · ext x
    rw [(shiftEdge G a b t bt).mem_neighborFinset a x]
    simp [shiftEdge,pairEnds,ab,at',and_comm]
  constructor
  · ext x
    rw [(shiftEdge G a b t bt).mem_neighborFinset b x]
    simp [shiftEdge,pairEnds,ab.symm,bt,or_comm]
  constructor
  · ext x
    rw [(shiftEdge G a b t bt).mem_neighborFinset t x]
    simp [shiftEdge,pairEnds,at'.symm,bt.symm,and_comm,or_comm]
  · intro x ha hb ht
    ext y
    rw [(shiftEdge G a b t bt).mem_neighborFinset x y]
    simp [shiftEdge,pairEnds,ha,hb,ht]
theorem unit_degree_transfer (G:SimpleGraph V)(a b:V)(gap:G.degree b+2≤G.degree a):
    ∃K:SimpleGraph V,K.degree a+1=G.degree a ∧ K.degree b=G.degree b+1 ∧
      ∀x,x≠a→x≠b→K.degree x=G.degree x := by
  have ab:a≠b:=by intro h; subst b; omega
  obtain ⟨t,tb,ag,bg⟩:=high_has_free G a b gap
  have at':a≠t:=ag.ne
  let K:=shiftEdge G a b t tb.symm
  obtain ⟨A,B,T,O⟩:=shiftEdge_neighbours G a b t ab at' tb.symm
  have aG := (G.mem_neighborFinset _ _).mpr ag
  have bG : t∉G.neighborFinset b:=by simpa using bg
  have tA := (G.mem_neighborFinset _ _).mpr ag.symm
  have tB : b∉(G.neighborFinset t).erase a := by
    intro h; exact bg (((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h)).symm)
  refine ⟨K,?_,?_,?_⟩
  · change (K.neighborFinset a).card+1=(G.neighborFinset a).card
    rw [show K.neighborFinset a=_ from A,Finset.card_erase_add_one aG]
  · change (K.neighborFinset b).card=(G.neighborFinset b).card+1
    rw [show K.neighborFinset b=_ from B,Finset.card_insert_of_notMem bG]
  · intro x ha hb
    change (K.neighborFinset x).card=(G.neighborFinset x).card
    by_cases h:x=t
    · subst x
      rw [show K.neighborFinset t=_ from T,Finset.card_insert_of_notMem tB,Finset.card_erase_add_one tA]
    · rw [show K.neighborFinset x=_ from O x ha hb h]
#print axioms high_has_free
#print axioms unit_degree_transfer
end KiwiLean.R007