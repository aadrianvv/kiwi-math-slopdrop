import KiwiLean.P25b.Acts

/-! R408 §5. Extract an honest composite arrow and the side fixing
property from any displayed, rendered interval. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {A B C : State P}
    {d e f : α → α} {l : Layer P} {t : Display P} {V : Finset α}

private theorem first (p : Fork A B C) (m : p.Real) (h : Render t B V e)
    (side : ∀ z ∈ V, d z = p.r.f (e z)) :
    Acts [⟨p.code,true,t⟩] p.l d := by
  have lab : Context.labels [⟨p.code,true,t⟩] = V := by simp [Context.labels,h.labels]
  refine ⟨.inl (mul_one _),m.1,?_,?_,?_⟩
  · rw [lab]
    intro z hz
    rw [side z hz]
    exact p.r.into (h.into hz)
  · rw [lab]
    apply p.left.relax
    rintro g hg
    refine ⟨hg.1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [side z hz]
    exact hg.2 _ (Set.mem_image_of_mem _ (h.into hz))
  intro W y g r U q dis eq fill
  rw [lab] at dis eq ⊢
  exact .fork p m (union_comm ..) dis.symm r (h.restrict U) fill
    (fun z hz => (eq z hz).trans (side z (mem_inter.mp hz).1))

private theorem second (p : Fork A B C) (m : p.Real) (h : Render t A V e)
    (side : ∀ z ∈ V, d z = p.l.f (e z)) :
    Acts [⟨p.code,false,t⟩] p.r d := by
  have lab : Context.labels [⟨p.code,false,t⟩] = V := by simp [Context.labels,h.labels]
  refine ⟨.inl (mul_one _),m.2,?_,?_,?_⟩
  · rw [lab]
    intro z hz
    rw [side z hz]
    exact p.l.into (h.into hz)
  · rw [lab]
    apply p.right.relax
    rintro g hg
    refine ⟨hg.1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [side z hz]
    exact hg.2 _ (Set.mem_image_of_mem _ (h.into hz))
  intro W y g r U q dis eq fill
  rw [lab] at dis eq ⊢
  exact .fork p m rfl dis (h.restrict U) r
    (fun z hz => (eq z hz).trans (side z (mem_inter.mp hz).1)) fill

private theorem layer (h : Render (l.fill t) A V d) :
    ∃ (B : State P) (a : Arrow B A) (f : α → α), Acts [l] a d ∧ Render t B t.labels f ∧
      Disjoint l.side.labels t.labels ∧ ∀ z ∈ t.labels, d z = a.f (f z) := by
  rcases l with ⟨o,b,s⟩
  cases b
  · unfold Layer.fill at h
    cases h with
    | fork p mv _ dis l r a b =>
      change Render s _ _ _ at l
      change Render t _ _ _ at r
      exact ⟨_,p.r,_,second p mv l a,r.labels.symm ▸ r,
        by rw [l.labels,r.labels]; exact dis,by rw [r.labels]; exact b⟩
  unfold Layer.fill at h
  cases h with
  | fork p mv _ dis l r a b =>
    change Render t _ _ _ at l
    change Render s _ _ _ at r
    exact ⟨_,p.l,_,first p mv r b,l.labels.symm ▸ l,
      by rw [r.labels,l.labels]; exact dis.symm,by rw [l.labels]; exact a⟩

theorem Render.peel {L : Context P} (h : Render (L.fill t) A V d) :
    ∃ (B : State P) (a : Arrow B A) (f : α → α), Acts L a d ∧ Render t B t.labels f ∧
      Disjoint L.labels t.labels ∧ ∀ z ∈ t.labels, d z = a.f (f z) := by
  induction L generalizing A V d with
  | nil =>
    change Render t A V d at h
    exact ⟨A,Arrow.identity A,d,Acts.nil _ _,h.labels.symm ▸ h,
      by simp [Context.labels],fun _ _ => rfl⟩
  | cons l L ih =>
    obtain ⟨B,a,f,m,q,dis,side⟩ := layer (l := l) (t := Context.fill L t) h
    obtain ⟨C,b,g,n,u,d',link⟩ := ih q
    rw [Context.labels_fill] at dis side
    have left := (disjoint_union_right.mp dis).1
    have top := (disjoint_union_right.mp dis).2
    have one : Context.labels [l] = l.side.labels := by simp [Context.labels]
    refine ⟨C,a.comp b,g,?_,u,?_,?_⟩
    · exact m.append n (fun _ _ => rfl) (fun z hz => side z (mem_union_left _ hz))
        (by rwa [one])
    · exact disjoint_union_left.mpr ⟨top,d'⟩
    exact fun z hz => (side z (mem_union_right _ hz)).trans (congrArg a.f (link z hz))

#print axioms Render.peel
end KiwiLean.P25b
