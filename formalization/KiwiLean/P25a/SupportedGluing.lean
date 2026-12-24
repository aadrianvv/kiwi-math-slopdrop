import KiwiLean.P25a.GuardActions

/-! Supported gluing and two-sided support (R407 §3).
Only a bound on complete types of tuples on one side of the cut is required. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι : Type*} {G : GroupOn α} {X : Set α} {A E F : Finset α}

def tests (G : GroupOn α) (X : Set α) : Set (GroupOn α) :=
  {H | ∃ T : Finset α, (∀ a ∈ T, a ∉ X) ∧ H = guard G T}

def ExteriorFinite (G : GroupOn α) (X : Set α) := JointFinite (tests G X) X

theorem ExteriorFinite.guarded (h : ExteriorFinite G X) (F : Finset α) :
    ExteriorFinite (guard G F) X := by
  classical
  intro n
  let T := {a ∈ F | a ∈ X}
  let U := {a ∈ F | a ∉ X}
  let v (a : T) : X := ⟨a,(mem_filter.mp a.property).2⟩
  let : Finite (Quotient (joint (tests G X) X (T ⊕ Fin n))) := JointFinite.arbitrary h _
  apply finite_of_code _ (fun x => Quotient.mk (joint (tests G X) X (T ⊕ Fin n)) (Sum.elim v x))
  rintro x y he _ ⟨D,hD,rfl⟩
  have ext : guard G (U ∪ D) ∈ tests G X := by
    refine ⟨_,?_,rfl⟩
    intro a ha
    exact (mem_union.mp ha).elim (fun k => (mem_filter.mp k).2) (hD a)
  obtain ⟨g,⟨hg,fix⟩,e⟩ := Quotient.exact he _ ext
  refine ⟨g,⟨⟨hg,?_⟩,fun a ha => fix a (mem_union_right _ ha)⟩,fun i => e (Sum.inr i)⟩
  intro a ha
  by_cases h : a ∈ X
  · exact e (Sum.inl ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)
  · exact fix a (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))

theorem ExteriorFinite.supported [Countable α] (h : ExteriorFinite G X)
    (cl : Closed G) (s : Stable (guard G A) X) : Supported G X := by
  classical
  have approx : Approximation (tests (guard G A) X) X := by
    refine ⟨⟨_,∅,by simp,rfl⟩,?_,?_,?_,?_,h.guarded A⟩
    · rintro _ ⟨T,hT,rfl⟩ _ ⟨U,hU,rfl⟩
      exact ⟨guard (guard G A) (T ∪ U),
        ⟨_,fun a ha => (mem_union.mp ha).elim (hT a) (hU a),rfl⟩,
        fun _ hg => ⟨hg.1,fun a ha => hg.2 a (mem_union_left _ ha)⟩,
        fun _ hg => ⟨hg.1,fun a ha => hg.2 a (mem_union_right _ ha)⟩⟩
    · rintro _ ⟨T,_,rfl⟩
      exact (cl.fix _).fix _
    · rintro _ ⟨T,_,rfl⟩ g hg
      exact s g hg.1
    · exact fun T hT => ⟨_,⟨T,hT,rfl⟩,fun _ hg => hg.2⟩
  apply Oligo.iff.mpr
  intro n
  let : Finite (Quotient (joint (tests (guard G A) X) X (Fin n))) := approx.finite _
  apply finite_of_code _ (Quotient.mk (joint (tests (guard G A) X) X (Fin n)))
  intro x y he
  obtain ⟨g,hg,out,e⟩ := approx.realize (Quotient.exact he)
  exact ⟨g,⟨(hg _ ⟨∅,by simp,rfl⟩).1.1,out⟩,e⟩

/-- A residual match within a named supported part can be made using its
own supported residual. The latter fixes everything on the other side. -/
theorem Supported.glue [Countable α] [Finite ι] (h : Supported G X)
    (cl : Closed G) (s : Stable (guard G E) X) {x y : ι → X}
    (m : Moves (residual (guard G E)) x y) :
    Moves (residual (support (guard G E) X)) x y := by
  have cg : Closed (guard G E) := cl.fix _
  have cs : Closed (support (guard G E) X) := cg.fix _
  have normal := s.normal.residual cs
  have o := (h.guarded E).residual cs (fun _ hg => hg.2)
  exact (normal.invariant X ι).residual cg s (o.finite _) m

theorem supported_le_guard (cl : Closed G) (keep : ∀ a ∈ F, a ∈ X → a ∈ E) :
    residual (support (guard G E) X) ≤ residual (guard G F) := by
  apply residual_mono ((cl.fix _).fix _)
  intro g hg
  refine ⟨hg.1.1,?_⟩
  intro a ha
  by_cases h : a ∈ X
  · exact hg.1.2 a (keep a ha h)
  · exact hg.2 a h

theorem Supported.compl [Countable α] (h : Supported G X) (cl : Closed G)
    (o : Oligo G Set.univ) (s : Stable (guard G A) X) : Supported G Xᶜ := by
  classical
  have cg : Closed (guard G A) := cl.fix _
  have oo := (o.guard A (by simp)).residual cg (by simp)
  apply Oligo.iff.mpr
  intro n
  let : Finite (Quotient (orbit (residual (guard G A)) Set.univ (Fin n))) := oo.finite _
  let incl (a : ↥(Xᶜ)) : (Set.univ : Set α) := ⟨a,Set.mem_univ _⟩
  apply finite_of_code _ (fun x => Quotient.mk (orbit (residual (guard G A)) Set.univ (Fin n))
    (incl ∘ x))
  intro x y he
  obtain ⟨g,hg,e⟩ := Quotient.exact he
  have gg := residual_le cg hg
  let p : Equiv.Perm ↥(Xᶜ) := g.subtypePerm (s.compl.iff gg)
  let r : Equiv.Perm α := Equiv.Perm.ofSubtype p
  have atD (a : α) (ha : a ∈ Xᶜ) : r a = g a := Equiv.Perm.ofSubtype_apply_of_mem p ha
  have atB (a : α) (ha : a ∉ Xᶜ) : r a = a := Equiv.Perm.ofSubtype_apply_of_not_mem p ha
  refine ⟨r,⟨?_,atB⟩,fun i => (atD _ (x i).property).trans (e i)⟩
  rw [← cl]
  intro T
  let U := {a ∈ T | a ∈ X}
  let v (a : U) : X := ⟨a,(mem_filter.mp a.property).2⟩
  have move : Moves (residual (guard G A)) v (s.push ⟨g,gg⟩ v) := ⟨g,hg,fun _ => rfl⟩
  obtain ⟨f,hf,d⟩ := h.glue cl s move
  have ff := residual_le (show Closed (support (guard G A) X) from cg.fix _) hf
  refine ⟨f⁻¹*g,G.mul_mem (G.inv_mem ff.1.1) gg.1,?_⟩
  intro a ha
  rw [Equiv.Perm.mul_apply]
  apply f.symm_apply_eq.mpr
  by_cases ax : a ∈ X
  · rw [atB _ (not_not.mpr ax)]
    exact (d ⟨a,mem_filter.mpr ⟨ha,ax⟩⟩).symm
  · rw [atD _ ax]
    exact (ff.2 _ (s.compl g gg a ax)).symm

#print axioms ExteriorFinite.supported
#print axioms Supported.glue
#print axioms Supported.compl
end KiwiLean.P25a
