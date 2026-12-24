import KiwiLean.P25b.ThreeBlocks

/-! R408 §§5–6. Assign each actual side label to exactly one copy
of a three-block interval. Two additional empty copies implement
the two intervening idempotent transfers. One permutation witnesses
that *all* old labels still have their original joint colour. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A : State P}
    {d f : α → α} {t : Display P} {U W V : Finset α} {L M R : Context P}
    {e : Products P}

/-- An additional empty copy may be inserted between the two
occupied copies because the idempotence equivalence can be lifted
while fixing every side point. -/
theorem Loop.three_move {G : GroupOn α} {F Z : Finset α} {S : Set α} {k : α → α}
    (p : Loop G F Z S k) (pl : Placed G F S k U W) (az : U ⊆ Z) (bz : W ⊆ Z) :
    Agree (guard (strong G F) U) ((W : Set α) ∪ k '' S) id (k ∘ k ∘ k) := by
  have dom : ((W : Set α) ∪ k '' S) ⊆ S :=
    Set.union_subset (fun _ hz => p.side (bz hz)) p.stable.image_subset
  have more := p.lift.map p.idem p.stable (p.stable.comp p.stable)
  exact Agree.trans pl ((more.mono dom).weaken (fun _ h => ⟨h.1,fun z hz => h.2 z (az hz)⟩))

variable [DecidableEq α]

def Context.duplicate (L : Context P) (U W : Finset α) (t : Display P) :=
  (L.restrict U).fill ((L.restrict ∅).fill ((L.restrict ∅).fill ((L.restrict W).fill t)))

theorem Acts.duplicate {a : Arrow A A} (act : Acts L a d) (tr : Render t A t.labels f)
    (hole : ∀ z ∈ t.labels, d z = a.f (f z))
    (sep : Disjoint L.labels t.labels)
    (cov : V = L.labels ∪ t.labels) (part : L.labels = U ∪ W)
    (dis : Disjoint U W)
    (mv : ∃ g ∈ A.H, (∀ z ∈ U, g (d z) = d z) ∧
      ∀ z ∈ W ∪ t.labels, g (d z) = a.f (a.f (a.f (d z))))
    (inj : Set.InjOn d (↑V : Set α)) :
    ∃ d', Faithful (L.duplicate U W t) A V d' ∧ ∃ g ∈ A.H, ∀ z ∈ V, g (d z) = d' z := by
  obtain ⟨g,hg,gU,gW⟩ := mv
  refine ⟨g ∘ d,⟨?_,fun _ hx _ hy he => inj hx hy (g.injective he)⟩,g,hg,fun _ _ => rfl⟩
  have uw : L.labels ∩ W = W := inter_eq_right.mpr (by rw [part]; exact subset_union_right)
  have uu : L.labels ∩ U = U := inter_eq_right.mpr (by rw [part]; exact subset_union_left)
  rw [part] at sep
  obtain ⟨ut,wt⟩ := disjoint_union_left.mp sep
  have lower : Render ((L.restrict W).fill t) A (W ∪ t.labels) d := by
    have l := act.fill tr W d (by rwa [uw]) (fun _ _ => rfl) hole
    rwa [uw] at l
  have low := act.empty_fill (act.empty_fill lower)
  have high := act.fill low U (g ∘ d) (by rw [uu]; exact disjoint_union_right.mpr ⟨dis,ut⟩)
    (by rw [uu]; exact gU) gW
  rw [uu,←union_assoc,←part,←cov] at high
  exact high

/-- Duplicate the entire interval with the first block assigned
upstairs and the third block assigned downstairs. -/
theorem Faithful.split [Infinite α] [Countable α] (laws : TupleLaws P.G)
    (o : ∀ n, Finite (TupleOrbits P.G α n))
    (h : Faithful (Context.fill (L ++ M ++ R) t) A V d)
    (le : Context.prod L = e) (me : Context.prod M = e) (re : Context.prod R = e)
    (idem : e * e = e) :
    ∃ U W : Finset α, Context.labels (L ++ M ++ R) = U ∪ W ∧
      L.labels ⊆ U ∧ R.labels ⊆ W ∧ Disjoint U W ∧
      ∃ d', Faithful (Context.duplicate (L ++ M ++ R) U W t) A V d' ∧
        ∃ g ∈ A.H, ∀ z ∈ V, g (d z) = d' z := by
  obtain ⟨a,b,c,f,ea,eb,ec,la,full,tr,dis,sep,last,hole⟩ := h.1.three le me re
  let D : Context P := L ++ M ++ R
  have ep : Context.prod D = e := by
    simp only [D,Context.prod_append,le,me,re,idem]
  have act := full.actual
  rw [ep] at act
  have loop := full.loop ep idem
  have left : L.labels ⊆ D.labels := by
    rw [Context.labels_append,Context.labels_append]
    exact subset_union_left.trans subset_union_left
  have right : R.labels ⊆ D.labels := by
    rw [Context.labels_append]
    exact subset_union_right
  have cov : V = D.labels ∪ t.labels := h.1.labels.symm.trans (Context.labels_fill D t)
  have inc : D.labels ⊆ V := by rw [cov]; exact subset_union_left
  have disImage : Disjoint (L.labels.image d) (R.labels.image d) := by
    refine disjoint_left.mpr ?_
    intro z hz h'z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp h'z
    have yx := h.2 (inc (right hy)) (inc (left hx)) eq
    exact disjoint_left.mp dis hx (yx ▸ hy)
  have last' : (↑(R.labels.image d) : Set α) ⊆ (a.f ∘ b.f) '' A.S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact last x hx
  obtain ⟨U',W',part,subL,subR,dis',ok⟩ := loop.split laws P.cl o
    ⟨a.into,act.agree ea⟩ ⟨b.into,act.agree eb⟩ ⟨c.into,act.agree ec⟩ rfl la.start_lift last'
    (image_subset_image left) (image_subset_image right) disImage
  let U := D.labels.filter (fun z => d z ∈ U')
  let W := D.labels.filter (fun z => d z ∈ W')
  have cover : D.labels = U ∪ W := by
    ext z
    constructor
    · intro hz
      have dm : d z ∈ U' ∪ W' := part ▸ mem_image_of_mem d hz
      rcases mem_union.mp dm with l|r
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,l⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,r⟩)
    intro hz
    exact (mem_union.mp hz).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have dd : Disjoint U W := disjoint_left.mpr (fun _ hx hy =>
    disjoint_left.mp dis' (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine ⟨U,W,cover,fun z hz => mem_filter.mpr ⟨left hz,subL (mem_image_of_mem d hz)⟩,
    fun z hz => mem_filter.mpr ⟨right hz,subR (mem_image_of_mem d hz)⟩,dd,
    full.duplicate tr hole sep cov cover dd ?_ h.2⟩
  have go := loop.three_move ok (by rw [part]; exact subset_union_left)
    (by rw [part]; exact subset_union_right)
  obtain ⟨g,hg,w⟩ := go ((W ∪ t.labels).image d) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with l|r
    · exact .inl (mem_filter.mp l).2
    exact .inr ⟨f x,tr.into r,(hole x r).symm⟩)
  exact ⟨g,hg.1,fun _ hz => hg.2 _ (mem_filter.mp hz).2,fun _ hz => w _ (mem_image_of_mem d hz)⟩

#print axioms Acts.duplicate
#print axioms Faithful.split
end KiwiLean.P25b
