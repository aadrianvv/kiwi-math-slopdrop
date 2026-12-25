import KiwiLean.R404.Dec25CorridorOrderedArms

/-! Discard the prefix up to the *last*, not first, encounter with the
inner square. Two disjoint connector paths inside this square can then
be joined to the original exterior tails without crossing a different
arm. This is purely deterministic and applies to any outer board. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock
open scoped Classical

theorem last_square_contact {U:Set Site}{p q:Site}{t:ℕ}(w:Walk U p q)
    (low:latticeDist 0 p≤t)(hi:t<latticeDist 0 q) :
    ∃ x:Site,latticeDist 0 x=t ∧
      Walk (U ∩ insert x (boxAround 0 t)ᶜ) x q := by
  let V:=(boxAround 0 t)ᶜ
  have far:q∈V:=not_le.mpr hi
  rcases w.symm.stay_or_first_exit far with all|⟨b,x,path,edge,xin,near⟩
  · exact (all.target_mem.2 low).elim
  have bfar:t<latticeDist 0 b:=lt_of_not_ge path.target_mem.2
  have close:latticeDist 0 x≤t:=not_not.mp near
  have step: latticeDist 0 b≤latticeDist 0 x+1:=
    (latticeDist_triangle 0 x b).trans (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  exact ⟨x,by omega,((path.mono (inter_subset_inter Subset.rfl (subset_insert _ _))).tail edge
    ⟨xin,mem_insert ..⟩).symm⟩

def connectors (D:Set Site)(x y u v:Site):Prop :=
  ∃ A B:Set Site,A⊆D ∧ B⊆D ∧ Disjoint A B ∧ Walk A x y ∧ Walk B u v

theorem carry_connectors {D H:Set Site}{P:Fin 4→Set Site}{x y:Fin 4→Site}
    (inner:H⊆D)(sub:∀i,P i⊆D)(near:∀i,P i⊆insert (x i) Hᶜ)
    (off:Pairwise fun i j=>Disjoint (P i) (P j))(road:∀i,Walk (P i) (x i) (y i))
    (joined:connectors H (x 0) (x 2) (x 1) (x 3)):
    connectors D (y 0) (y 2) (y 1) (y 3):=by
  obtain ⟨A,B,a,b,g,one,two⟩:=joined
  let extend (X:Set Site) (i j:Fin 4):=X∪(P i∪P j)
  have carry {X:Set Site}{i j:Fin 4}(h:Walk X (x i) (x j)):Walk (extend X i j) (y i) (y j):=
    ((road i).symm.mono (subset_union_left.trans subset_union_right)).trans
      ((h.mono subset_union_left).trans ((road j).mono (subset_union_right.trans subset_union_right)))
  have no1 {i:Fin 4}(hit:x i∈A):Disjoint (P i) B:=by
    apply disjoint_left.mpr
    intro z h k
    rcases near i h with rfl|e
    · exact disjoint_left.mp g hit k
    · exact e (b k)
  have no2 {i:Fin 4}(hit:x i∈B):Disjoint A (P i):=by
    apply disjoint_left.mpr
    intro z k h
    rcases near i h with rfl|e
    · exact disjoint_left.mp g k hit
    · exact e (a k)
  refine ⟨extend A 0 2,extend B 1 3,union_subset (a.trans inner) (union_subset (sub _) (sub _)),
    union_subset (b.trans inner) (union_subset (sub _) (sub _)),?_,carry one,carry two⟩
  simp only [extend,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨g,no1 one.1,no1 one.target_mem⟩,⟨no2 two.1,off (by decide),off (by decide)⟩,
    no2 two.target_mem,off (by decide),off (by decide)⟩

#print axioms last_square_contact
#print axioms carry_connectors
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
