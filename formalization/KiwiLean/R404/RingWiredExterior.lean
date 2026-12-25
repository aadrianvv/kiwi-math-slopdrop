import KiwiLean.R404.TriangularContourBoxes

/-! # A wired connected patch read by three unpainted exterior walks

Opening one patch is literally a graph contraction. If its two banks
are outside the patch, it changes their connectivity precisely when
both banks reach a neighbor of the patch but do not reach one another
in the exterior. No arm separation, independence or planar limit is
used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set

def across (W P Q : Set Site) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Walk W x y

def shore (C : Set Site) : Set Site := {u | ∃ v ∈ C, adjacent u v}

private theorem first_touch {W C : Set Site} {x y : Site} (outx : x ∉ C)
    (h : Walk (W ∪ C) x y) :
    Walk W x y ∨ ∃ u ∈ shore C, Walk W x u := by
  rcases h.stay_or_first_exit (D:=Cᶜ) outx with stay|⟨u,v,path,adj,_,inc⟩
  · exact .inl (stay.mono fun _ hz => hz.1.resolve_right hz.2)
  exact .inr ⟨u, ⟨v, by simpa only [mem_compl_iff,not_not] using inc, adj⟩,
    path.mono fun _ hz => hz.1.resolve_right hz.2⟩

/-- Contracting an arbitrary connected site set. All three predicates on
the right use only W, never the filled graph. -/
theorem wired_crossing {W C P Q : Set Site}
    (con : ∀ x ∈ C, ∀ y ∈ C, Walk C x y)
    (out : Disjoint C (P ∪ Q)) :
    across (W ∪ C) P Q ↔ across W P Q ∨ (across W P (shore C) ∧ across W Q (shore C)) := by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    by_cases ordinary : across W P Q
    · exact .inl ordinary
    have no : ¬Walk W x y := fun p => ordinary ⟨x,hx,y,hy,p⟩
    have offx : x ∉ C := fun hit => disjoint_left.mp out hit (.inl hx)
    have offy : y ∉ C := fun hit => disjoint_left.mp out hit (.inr hy)
    exact .inr ⟨⟨x,hx,(first_touch offx path).resolve_left no⟩,
      ⟨y,hy,(first_touch offy path.symm).resolve_left (fun p => no p.symm)⟩⟩
  rintro (⟨x,hx,y,hy,path⟩|⟨⟨x,hx,u,⟨v,hv,uv⟩,left⟩,⟨y,hy,s,⟨t,ht,st⟩,right⟩⟩)
  · exact ⟨x,hx,y,hy,path.mono subset_union_left⟩
  have p := (left.mono (show W ⊆ W ∪ C from subset_union_left)).tail uv (.inr hv)
  have q := (right.mono (show W ⊆ W ∪ C from subset_union_left)).tail st (.inr ht)
  exact ⟨x,hx,y,hy,(p.trans ((con v hv t ht).mono subset_union_right)).trans q.symm⟩

/-- The actual graph-theoretic switch, one ordered triple of ordinary
connectivity tests on the same punctured domain. -/
theorem wired_switch {W C P Q : Set Site}
    (con : ∀ x ∈ C, ∀ y ∈ C, Walk C x y)
    (out : Disjoint C (P ∪ Q)) :
    (across (W ∪ C) P Q ∧ ¬across W P Q) ↔
      across W P (shore C) ∧ across W Q (shore C) ∧ ¬across W P Q := by
  rw [wired_crossing con out]
  tauto

/-- The shoulder is the actual single lattice layer immediately outside
an axial square, when read by a walk which avoids the square. -/
theorem box_contact_rim {a u : Site} {n : ℕ} (off : u ∉ boxAround a n) :
    u ∈ shore (boxAround a n) → latticeDist a u = n+1 := by
  rintro ⟨v,hv,adj⟩
  have t := (latticeDist_triangle a v u).trans
    (Nat.add_le_add (show latticeDist a v ≤ n from hv)
      (adjacent_latticeDist_le_one (adjacent_symm adj)))
  exact le_antisymm t (Nat.succ_le_of_lt (lt_of_not_ge off))

#print axioms wired_switch
#print axioms box_contact_rim
end KiwiLean.R404.Triangular.RimRead
