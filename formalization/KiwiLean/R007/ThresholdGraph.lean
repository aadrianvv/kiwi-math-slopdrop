import KiwiLean.R007.ThresholdShape
import Mathlib.Combinatorics.SimpleGraph.Finite
/-! An actual simple undirected threshold graph realizing the intermediate
diagram, for every sufficiently long vertex list (allowing isolated padding). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007.Shelf
open YoungDiagram Finset
variable {d:ℕ}
def graph (p:Shelf d)(N:ℕ):SimpleGraph (Fin N) where
  Adj x y := (x.val<y.val ∧ x.val<d ∧ y.val≤p.roof x.val) ∨ (y.val<x.val ∧ y.val<d ∧ x.val≤p.roof y.val)
  symm := ⟨by intro x y h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro x h; rcases h with h|h <;> exact (Nat.lt_irrefl _) h.1⟩
theorem adj_small (p:Shelf d){N:ℕ}(x y:Fin N)(xd:x.val<d):
    (p.graph N).Adj x y ↔ y.val≤p.roof x.val ∧ y.val≠x.val := by
  change (_ ∨ _) ↔ _
  constructor
  · rintro (⟨xy,_,yr⟩|⟨yx,_,_⟩)
    · exact ⟨yr,xy.ne'⟩
    · exact ⟨yx.le.trans (xd.le.trans (p.roof_covers xd)),yx.ne⟩
  · rintro ⟨yr,ne⟩
    by_cases h:x.val<y.val
    · exact Or.inl ⟨h,xd,yr⟩
    · have h':y.val<x.val:=by omega
      exact Or.inr ⟨h',h'.trans xd,xd.le.trans (p.roof_covers (h'.trans xd))⟩
theorem adj_large (p:Shelf d){N:ℕ}(x y:Fin N)(xd:d≤x.val):
    (p.graph N).Adj x y ↔ (x.val,y.val)∈p.shape := by
  rw [p.mem_shape]
  change ((x.val<y.val ∧ x.val<d ∧ _) ∨ (y.val<x.val ∧ y.val<d ∧ _)) ↔ ((x.val<d ∧ _) ∨ (y.val<d ∧ _))
  constructor
  · rintro (⟨_,bad,_⟩|⟨_,yd,yr⟩)
    · omega
    · exact Or.inr ⟨yd,yr⟩
  · rintro (⟨bad,_⟩|⟨yd,yr⟩)
    · omega
    · exact Or.inr ⟨yd.trans_le xd,yd,yr⟩
theorem shape_height_fits (p:Shelf d):p.shape.colLen 0≤p.width := by
  by_contra! h
  have H:=p.inside_room ((p.mem_shape _ _).mp (mem_iff_lt_colLen.mpr h))
  omega
theorem degree_shape (p:Shelf d)(N:ℕ)(pN:p.width≤N)(i:Fin N):
    (p.graph N).degree i=p.shape.rowLen i.val := by
  let G:=p.graph N
  let neigh:Finset ℕ:=(G.neighborFinset i).image Fin.val
  have eq:neigh.card=G.degree i:=by rw [show neigh=(G.neighborFinset i).image Fin.val from rfl,Finset.card_image_of_injective _ Fin.val_injective,SimpleGraph.card_neighborFinset_eq_degree]
  rw [show (p.graph N).degree i=neigh.card from eq.symm]
  by_cases id:i.val<d
  · have S:neigh=(range (p.roof i.val+1)).erase i.val:=by
      ext t
      simp only [neigh,mem_image,SimpleGraph.mem_neighborFinset,mem_erase,mem_range]
      constructor
      · rintro ⟨x,h,rfl⟩
        obtain ⟨H,K⟩:=(p.adj_small i x id).mp h
        exact ⟨K,Nat.lt_succ_of_le H⟩
      · rintro ⟨ne,tm⟩
        have cap:=p.roof_room id
        let x:Fin N:=⟨t,by omega⟩
        exact ⟨x,(p.adj_small i x id).mpr ⟨by change t≤p.roof i.val; omega,ne⟩,rfl⟩
    have H:i.val∈range (p.roof i.val+1):=mem_range.mpr (by have :=p.roof_covers id; omega)
    rw [S,Finset.card_erase_of_mem H,card_range,p.row_shape id]
    omega
  · have S:neigh=range (p.shape.rowLen i.val):=by
      ext t
      simp only [neigh,mem_image,SimpleGraph.mem_neighborFinset,mem_range]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact mem_iff_lt_rowLen.mp ((p.adj_large i x (Nat.le_of_not_gt id)).mp h)
      · intro ht
        have h:(i.val,t)∈p.shape:=mem_iff_lt_rowLen.mpr ht
        have cap: t<p.width:=(p.inside_room ((p.mem_shape _ _).mp h)).2
        let x:Fin N:=⟨t,cap.trans_le pN⟩
        exact ⟨x,(p.adj_large i x (Nat.le_of_not_gt id)).mpr h,rfl⟩
    rw [S,card_range]
#print axioms degree_shape
end KiwiLean.R007.Shelf