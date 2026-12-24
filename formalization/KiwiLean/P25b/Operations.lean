import KiwiLean.P25b.Avoidance

/-! R408 §2. A child state contains all unary residual orbits meeting
the data or the guard. On this whole domain, including the additional
guard entries, either child can act independently of the entire image
of the other child. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {S T X : Set α} {e f : α → α}
    {F E D U V W : Finset α}

def Scope (G : GroupOn α) (F V : Finset α) :=
  {z | ∃ x ∈ ((F : Set α) ∪ V), ∃ g ∈ strong G F, g x = z}

theorem Scope.base : ((F : Set α) ∪ V) ⊆ Scope G F V :=
  fun x hx => ⟨x,hx,1,Subgroup.one_mem _,rfl⟩

theorem Scope.stable : Stable (strong G F) (Scope G F V) := by
  rintro h hh _ ⟨x,hx,g,hg,rfl⟩
  exact ⟨x,hx,h*g,Subgroup.mul_mem _ hh hg,rfl⟩

theorem Scope.bound (cl : Closed G) (s : Stable (guard G E) X) (u : (U : Set α) ⊆ X) :
    Scope G E U ⊆ X ∪ (E : Set α) := by
  rintro _ ⟨x,hx,g,hg,rfl⟩
  have t := residual_le (cl.fix _) hg
  rcases hx with k|k
  · rw [t.2 x k]
    exact .inr k
  exact .inl (s _ t _ (u k))

theorem Agree.self_lifts (a : Agree H S id e) : Lifts H H S e := by
  classical
  intro V hv g hg u
  obtain ⟨p,hp,w⟩ := a (V ∪ V.image g) (by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hv h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact u hy)
  refine ⟨p*g*p⁻¹,H.mul_mem (H.mul_mem hp hg) (H.inv_mem hp),?_⟩
  intro z hz
  change p (g (p.symm (e z))) = _
  rw [show p.symm (e z) = z from p.symm_apply_eq.mpr (w z (mem_union_left _ hz)).symm]
  exact w _ (mem_union_right _ (mem_image_of_mem g hz))

/-- The extra guard names are held fixed even when they lie on the
other child’s side. -/
theorem lift_named (cl : Closed G) (cut : Independent G F E X) :
    Lifts (strong G E) (P25a.fix (strong G F) (Xᶜ ∪ E)) (X ∪ E) id := by
  classical
  intro V hv g hg gv
  have fix := (residual_le (cl.fix _) hg).2
  obtain ⟨f,hf,w,out⟩ := cut (side (V ∪ E) X) g hg
    (fun _ hz => side_sub _ _ hz) (by
      intro z hz
      obtain ⟨h,x⟩ := mem_side.mp hz
      rcases mem_union.mp h with k|k
      · rcases gv k with m|m
        · exact m
        rw [show g z = z from g.injective (fix _ m)]
        exact x
      rw [fix _ k]
      exact x)
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · intro z hz
    rcases hz with h|h
    · exact out z h
    by_cases k : z ∈ X
    · exact (w _ (mem_side.mpr ⟨mem_union_right _ h,k⟩)).trans (fix _ h)
    exact out z k
  intro z hz
  by_cases k : z ∈ X
  · exact w _ (mem_side.mpr ⟨mem_union_left _ hz,k⟩)
  exact (out z k).trans (fix z ((hv hz).resolve_left k)).symm

/-- An operation on one side of a cut, before choosing representative
coordinates for the states. -/
structure Arm (G : GroupOn α) (F V E U : Finset α) (X : Set α) (e : α → α) : Prop where
  moves : Agree (strong G E) Set.univ id e
  kept : ∀ z ∈ U, e z = z
  bound : Set.MapsTo e (Scope G E U) (X ∪ E)
  into : Set.MapsTo e (Scope G E U) (Scope G F V)
  lift : Lifts (strong G E) (P25a.fix (strong G F) (Xᶜ ∪ E)) (Scope G E U) e

theorem arm (cl : Closed G) (cut : Independent G F E X)
    (small : ((E : Set α) ∪ U) ⊆ ((F : Set α) ∪ V))
    (move : Agree (strong G E) Set.univ id e)
    (kept : ∀ z ∈ U, e z = z)
    (bound : Set.MapsTo e (Scope G E U) (X ∪ E)) : Arm G F V E U X e := by
  have lift := (move.mono (Set.subset_univ (Scope G E U))).self_lifts.comp
    (lift_named cl cut) bound
  refine ⟨move,kept,bound,?_,lift⟩
  rintro _ ⟨x,hx,g,hg,rfl⟩
  have in0 : x ∈ Scope G E U := Scope.base hx
  obtain ⟨f,hf,w⟩ := lift {x} (by simpa using in0) g hg
    (by intro z hz; rw [mem_singleton.mp hz]; exact Scope.stable _ hg x in0)
  have ex : e x = x := by
    rcases hx with k|k
    · obtain ⟨p,hp,b⟩ := move {x} (Set.subset_univ _)
      exact (b x (mem_singleton_self _)).symm.trans ((residual_le (cl.fix _) hp).2 x k)
    exact kept _ k
  exact ⟨x,small hx,f,hf.1,(congrArg f ex.symm).trans (w _ (mem_singleton_self _))⟩

/-- The two gluing laws are stated on all finite inputs, not just
ones realized by the data at this node. -/
structure Joint (G : GroupOn α) (F V E U D W : Finset α) (e f : α → α) : Prop where
  left : Set.MapsTo e (Scope G E U) (Scope G F V)
  right : Set.MapsTo f (Scope G D W) (Scope G F V)
  moveLeft : Agree G Set.univ id e
  moveRight : Agree G Set.univ id f
  keepLeft : ∀ z ∈ U, e z = z
  keepRight : ∀ z ∈ W, f z = z
  liftLeft : Lifts (strong G E) (P25a.fix (strong G F) (f '' Scope G D W)) (Scope G E U) e
  liftRight : Lifts (strong G D) (P25a.fix (strong G F) (e '' Scope G E U)) (Scope G D W) f

theorem arms_joint (cl : Closed G) (l : Arm G F V E U X e) (r : Arm G F V D W Xᶜ f)
    (dl : (D : Set α) ⊆ Xᶜ ∪ E) (er : (E : Set α) ⊆ X ∪ D) :
    Joint G F V E U D W e f := by
  refine ⟨l.into,r.into,l.moves.weaken (fun _ h => (residual_le (cl.fix _) h).1),
    r.moves.weaken (fun _ h => (residual_le (cl.fix _) h).1),l.kept,r.kept,?_,?_⟩
  · intro T ht g hg u
    obtain ⟨q,hq,w⟩ := l.lift T ht g hg u
    refine ⟨q,⟨hq.1,?_⟩,w⟩
    rintro z ⟨y,hy,rfl⟩
    exact hq.2 _ ((r.bound hy).elim Or.inl (fun h => dl h))
  intro T ht g hg u
  obtain ⟨q,hq,w⟩ := r.lift T ht g hg u
  refine ⟨q,⟨hq.1,?_⟩,w⟩
  rintro z ⟨y,hy,rfl⟩
  apply hq.2
  rw [compl_compl]
  exact (l.bound hy).elim Or.inl (fun h => er h)

#print axioms arm
#print axioms arms_joint
end KiwiLean.P25b
