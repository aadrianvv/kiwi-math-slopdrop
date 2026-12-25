import KiwiLean.R404.RingWiredExterior

/-! # Finite deterministic paints are read on the unpainted exterior

The observable bank family consists of the two test banks and one
outer-neighbor shoulder per connected painted piece. Its pairwise open
connectivity matrix suffices simultaneously for *all* masks: no
configuration with changed bits has to be coupled. Incidences between
a bank and a painted piece are deterministic and are allowed even for
clipped or touching patches. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set

def reaches (W C P : Set Site) : Prop :=
  (P ∩ C).Nonempty ∨ across W P (shore C)

private theorem from_bank {W C P : Set Site} (h : reaches W C P) :
    ∃ x ∈ P, ∃ v ∈ C, Walk (W ∪ C) x v := by
  rcases h with ⟨x,hp,hc⟩|⟨x,hp,u,⟨v,hv,uv⟩,path⟩
  · exact ⟨x,hp,x,hc,Walk.refl (.inr hc)⟩
  exact ⟨x,hp,v,hv,(path.mono (show W ⊆ W ∪ C from subset_union_left)).tail uv (.inr hv)⟩

private theorem to_bank {W C P : Set Site} {x y : Site} (hx : x ∈ P)
    (path : Walk (W ∪ C) x y) (no : ¬Walk W x y) : reaches W C P := by
  by_cases xc : x ∈ C
  · exact .inl ⟨x,hx,xc⟩
  rcases path.stay_or_first_exit (D:=Cᶜ) xc with stay|⟨u,v,p,edge,_,inside⟩
  · exact False.elim (no (stay.mono fun _ hz => hz.1.resolve_right hz.2))
  exact .inr ⟨x,hx,u,⟨v,by simpa only [mem_compl_iff,not_not] using inside,edge⟩,
    p.mono fun _ hz => hz.1.resolve_right hz.2⟩

theorem wired_with_contacts {W C P Q : Set Site}
    (con : ∀ x ∈ C, ∀ y ∈ C, Walk C x y) :
    across (W ∪ C) P Q ↔ across W P Q ∨ reaches W C P ∧ reaches W C Q := by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    by_cases ordinary : across W P Q
    · exact .inl ordinary
    have no : ¬Walk W x y := fun p => ordinary ⟨x,hx,y,hy,p⟩
    exact .inr ⟨to_bank hx path no,to_bank hy path.symm (fun p => no p.symm)⟩
  rintro (⟨x,hx,y,hy,path⟩ | ⟨l,r⟩)
  · exact ⟨x,hx,y,hy,path.mono subset_union_left⟩
  obtain ⟨x,hx,v,hv,p⟩ := from_bank l
  obtain ⟨y,hy,t,ht,q⟩ := from_bank r
  exact ⟨x,hx,y,hy,(p.trans ((con v hv t ht).mono subset_union_right)).trans q.symm⟩

def filled {ι : Type*} (C : ι → Set Site) (W : Set Site) : List ι → Set Site
  | [] => W
  | i :: is => filled C W is ∪ C i

/-- Two meshes, two colors/domains if desired, and an arbitrary enabled
sublist. If the ordinary positive bank-to-bank tests agree and the
deterministic incidences correspond, every filled crossing agrees. -/
theorem network_transfer {ι α : Type*} (C C' : ι → Set Site)
    (B B' : α → Set Site) (label : ι → α) (W W' : Set Site)
    (con : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, Walk (C i) x y)
    (con' : ∀ i, ∀ x ∈ C' i, ∀ y ∈ C' i, Walk (C' i) x y)
    (shoulder : ∀ i, B (label i) = shore (C i))
    (shoulder' : ∀ i, B' (label i) = shore (C' i))
    (inc : ∀ j i, (B j ∩ C i).Nonempty ↔ (B' j ∩ C' i).Nonempty)
    (obs : ∀ j k, across W (B j) (B k) ↔ across W' (B' j) (B' k))
    (chosen : List ι) : ∀ j k, across (filled C W chosen) (B j) (B k) ↔
      across (filled C' W' chosen) (B' j) (B' k) := by
  induction chosen with
  | nil => exact obs
  | cons i is ih =>
    intro j k
    simp only [filled,wired_with_contacts (con i),wired_with_contacts (con' i),reaches,
      ← shoulder i,← shoulder' i]
    exact or_congr (ih j k) (and_congr (or_congr (inc j i) (ih j (label i)))
      (or_congr (inc k i) (ih k (label i))))

/-- One-sided data are enough for a positive read. No subtraction or
two-sided price is hidden in the reconstruction. -/
theorem network_mono {ι α : Type*} (C C' : ι → Set Site)
    (B B' : α → Set Site) (label : ι → α) (W W' : Set Site)
    (con : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, Walk (C i) x y)
    (con' : ∀ i, ∀ x ∈ C' i, ∀ y ∈ C' i, Walk (C' i) x y)
    (shoulder : ∀ i, B (label i) = shore (C i))
    (shoulder' : ∀ i, B' (label i) = shore (C' i))
    (inc : ∀ j i, (B j ∩ C i).Nonempty → (B' j ∩ C' i).Nonempty)
    (obs : ∀ j k, across W (B j) (B k) → across W' (B' j) (B' k))
    (chosen : List ι) : ∀ j k, across (filled C W chosen) (B j) (B k) →
      across (filled C' W' chosen) (B' j) (B' k) := by
  induction chosen with
  | nil => exact obs
  | cons i is ih =>
    intro j k h
    obtain (h|⟨p,q⟩) := (wired_with_contacts (con i)).mp h
    · exact (wired_with_contacts (con' i)).mpr (.inl (ih j k h))
    have step {a : α} (z : reaches (filled C W is) (C i) (B a)) :
        reaches (filled C' W' is) (C' i) (B' a) := by
      rcases z with y|y
      · exact .inl (inc a i y)
      right
      rw [← shoulder i] at y
      rw [← shoulder' i]
      exact ih _ _ y
    exact (wired_with_contacts (con' i)).mpr (.inr ⟨step p,step q⟩)

#print axioms wired_with_contacts
#print axioms network_transfer
#print axioms network_mono
end KiwiLean.R404.Triangular.RimRead
