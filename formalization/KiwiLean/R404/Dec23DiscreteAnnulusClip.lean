import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Function

/-! Crop monochromatic paths to the actual edge boundaries of two nested sets of cells.
Endpoints are cells on the annulus side; every retained cell lies in the annulus.
This is a graph lemma, not an assumed percolation arm comparison. -/

noncomputable section
open Set Relation Function
open scoped Classical

namespace KiwiLean.R404.PolyClip

variable {α : Type*} (G : SimpleGraph α)

def Restricted (V : Set α) (x y : α) : Prop :=
  x ∈ V ∧ ReflTransGen (fun u v => G.Adj u v ∧ v ∈ V) x y

variable {G}

private theorem first_mem {V : Set α} {x y : α} (w : Restricted G V x y) : y ∈ V := by
  rcases w.2 with _ | ⟨_,e⟩
  · exact w.1
  · exact e.2

private theorem join {V : Set α} {x y z : α} (w : Restricted G V x y)
    (u : Restricted G V y z) : Restricted G V x z := ⟨w.1,w.2.trans u.2⟩

private theorem backwards {V : Set α} {x y : α} (w : Restricted G V x y) :
    Restricted G V y x := by
  obtain ⟨hx,h⟩ := w
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | tail hprev he ih =>
    exact join ⟨he.2,ReflTransGen.single ⟨he.1.symm,first_mem (G:=G) ⟨hx,hprev⟩⟩⟩ ih

private theorem inside_or_exit {V D : Set α} {x y : α} (w : Restricted G V x y)
    (hx : x ∈ D) : Restricted G (V ∩ D) x y ∨
      ∃ u v, Restricted G (V ∩ D) x u ∧ G.Adj u v ∧ v ∈ V ∧ v ∉ D := by
  obtain ⟨hxV,h⟩ := w
  induction h with
  | refl => exact Or.inl ⟨⟨hxV,hx⟩,.refl⟩
  | @tail a b _ e ih =>
    rcases ih with hold | crossed
    · by_cases hb : b ∈ D
      · exact Or.inl ⟨hold.1,hold.2.tail ⟨e.1,e.2,hb⟩⟩
      · exact Or.inr ⟨a,b,hold,e.1,e.2,hb⟩
    · exact Or.inr crossed

private theorem retain_simple {V : Set α} {x y : α} (w : Restricted G V x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ V := by
  obtain ⟨hx,h⟩ := w
  have H : ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ V := by
    induction h with
    | refl => exact ⟨.nil,by simpa using hx⟩
    | @tail a b _ e ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨p.concat e.1,fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hv
      exact hv.elim (hp v) (fun f => f.symm ▸ e.2)
  obtain ⟨p,hp⟩ := H
  exact ⟨p.bypass,p.bypass_isPath,fun z hz => hp z (p.support_bypass_subset_support hz)⟩

/-- An intrinsic, loop-erased path of cells in O minus I, starting at an
inner-side contact edge and ending at an outer-side contact edge. -/
def Crosses (I O V : Set α) : Prop :=
  ∃ x y, (∃ i ∈ I, G.Adj i x) ∧ (∃ o ∉ O, G.Adj y o) ∧
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ V ∧ z ∈ O ∧ z ∉ I

/-- Last exit from I, first exit from O. No planarity, cyclic-order
postulate, arm separation or color switching enters this inclusion. -/
theorem crop {I O V : Set α} {a b : α} (near : a ∈ I) (far : b ∉ O)
    (nest : I ⊆ O) (gap : ∀ i ∈ I, ∀ v, G.Adj i v → v ∈ O)
    (path : Restricted G V a b) : Crosses (G:=G) I O V := by
  rcases inside_or_exit path (nest near) with h | ⟨u,v,w,uv,_,vout⟩
  · exact (far (first_mem h).2).elim
  · have uout : u ∉ I := fun h => vout (gap u h v uv)
    rcases inside_or_exit (backwards w) (show u ∈ Iᶜ from uout) with h | ⟨x,i,r,xi,_,outside⟩
    · exact ((first_mem h).2 near).elim
    · have ii : i ∈ I := by simpa using outside
      obtain ⟨p,hs,hp⟩ := retain_simple (backwards r)
      exact ⟨x,u,⟨i,ii,xi.symm⟩,⟨v,vout,uv⟩,p,hs,fun z hz =>
        ⟨(hp z hz).1.1,(hp z hz).1.2,(hp z hz).2⟩⟩

/-- The classical polychromatic event: j disjoint simple cell crossings,
and both colors occur. There is deliberately no cyclic order condition. -/
def Polychromatic (j : ℕ) (I O : Set α) (ω : α → Bool) : Prop :=
  ∃ (colors : Fin j → Bool) (V : Fin j → Set α),
    (∃ i,colors i = true) ∧ (∃ i,colors i = false) ∧ Pairwise (Disjoint on V) ∧
    ∀ i, Crosses (G:=G) I O (V i ∩ {z | ω z = colors i})

/-- The whole bundle is clipped simultaneously in its own pairwise disjoint
supports. The number of paths and their actual colors survive. -/
theorem bundle_crop {ι : Type*} {j : ℕ} (e : Fin j ≃ ι) {I O : Set α}
    {ω : α → Bool} (colors : ι → Bool) (V : ι → Set α) (a b : ι → α)
    (white : ∃ i, colors i = true) (black : ∃ i, colors i = false)
    (disj : Pairwise (Disjoint on V)) (colored : ∀ i,∀ z ∈ V i, ω z = colors i)
    (near : ∀ i, a i ∈ I) (far : ∀ i, b i ∉ O) (nest : I ⊆ O)
    (gap : ∀ i ∈ I, ∀ v, G.Adj i v → v ∈ O)
    (w : ∀ i, Restricted G (V i) (a i) (b i)) : Polychromatic (G:=G) j I O ω := by
  obtain ⟨i,hi⟩ := white
  obtain ⟨k,hk⟩ := black
  refine ⟨colors ∘ e,V ∘ e,⟨e.symm i,by simpa using hi⟩,
    ⟨e.symm k,by simpa using hk⟩,fun i k ne => disj (e.injective.ne ne),?_⟩
  intro l
  obtain ⟨x,y,hx,hy,p,hp,hz⟩ := crop (near (e l)) (far (e l)) nest gap (w (e l))
  exact ⟨x,y,hx,hy,p,hp,fun z h =>
    ⟨⟨(hz z h).1,colored (e l) z (hz z h).1⟩,(hz z h).2⟩⟩

#print axioms crop
#print axioms bundle_crop

end KiwiLean.R404.PolyClip
