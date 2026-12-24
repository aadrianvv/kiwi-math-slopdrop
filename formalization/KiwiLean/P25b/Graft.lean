import KiwiLean.P25b.Picture
import KiwiLean.P25b.Duplicate

/-! R408 §6. Replace an arbitrary subtree by one with the same strong
colour. Lift its change of coordinates through the context fixing all
side leaves, even when the path passes through earlier guards. -/
namespace KiwiLean.P25b
open Surgery Finset
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {A : State P}
    {d : α → α} {V : Finset α} {t : Display P} {L : Context P}

theorem Display.unchanged (t : Display P) (U : Finset α) (h : t.labels ⊆ U) :
    t.restrict U = t := by
  induction t with
  | leaf c =>
    rcases c with _|⟨c,z⟩
    · rfl
    rw [Display.restrict,ite_eq_left (h (mem_singleton_self _))]
  | fork o kids ih =>
    rw [Display.restrict]
    congr 1
    funext b
    apply ih
    rw [Display.labels] at h
    cases b
    · exact subset_union_right.trans h
    exact subset_union_left.trans h

theorem Context.unchanged (L : Context P) (U : Finset α) (h : L.labels ⊆ U) :
    L.restrict U = L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    change l.side.labels ∪ Context.labels L ⊆ U at h
    change {l with side := l.side.restrict U} :: Context.restrict U L = _
    rw [l.side.unchanged U (subset_union_left.trans h),ih (subset_union_right.trans h)]

theorem Faithful.congr (r : Faithful t A V d) {f : α → α} (e : ∀ z ∈ V, f z = d z) :
    Faithful t A V f := by
  refine ⟨r.1.congr e,?_⟩
  intro x hx y hy eq
  exact r.2 hx hy ((e x hx).symm.trans (eq.trans (e y hy)))

/-- The selected hole is faithful. Every replacement in the same
strong orbit extends to a replacement of the full tree. -/
theorem Faithful.graft (r : Faithful (L.fill t) A V d) :
    ∃ B f, Faithful t B t.labels f ∧
      ∀ (u : Display P) (g : Equiv.Perm α), g ∈ B.H → Faithful u B t.labels (g ∘ f) →
        ∃ q ∈ A.H, Faithful (L.fill u) A V (q ∘ d) := by
  obtain ⟨B,a,f,act,sub,dis,hole⟩ := r.1.peel
  have cov := r.1.labels
  rw [Context.labels_fill] at cov
  have tv : t.labels ⊆ V := subset_union_right.trans_eq cov
  have inject : Set.InjOn f (↑t.labels : Set α) := by
    intro x hx y hy eq
    exact r.2 (tv hx) (tv hy) ((hole x hx).trans ((congrArg a.f eq).trans (hole y hy).symm))
  refine ⟨B,f,⟨sub,inject⟩,?_⟩
  intro u g hg good
  have maps : Set.MapsTo g ((↑(t.labels.image f)) : Set α) B.S := by
    rw [coe_image]
    rintro _ ⟨z,hz,rfl⟩
    exact good.1.into hz
  obtain ⟨q,hq,lift⟩ := act.lift _ (by rw [coe_image]; exact sub.into.image_subset) g hg maps
  refine ⟨q,hq.1,?_,fun _ hx _ hy eq => r.2 hx hy (q.injective eq)⟩
  have fill := act.fill good.1 L.labels (q ∘ d) (by rwa [inter_self])
    (fun z hz => hq.2 _ (Set.mem_image_of_mem _ (mem_inter.mp hz).1))
    (fun z hz => by
      change q (d z) = a.f (g (f z))
      rw [hole z hz]
      exact lift _ (mem_image_of_mem _ hz))
  rwa [Context.unchanged _ _ (Subset.refl _),inter_self,cov] at fill

#print axioms Faithful.graft
end KiwiLean.P25b
