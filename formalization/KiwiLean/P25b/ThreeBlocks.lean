import KiwiLean.P25b.Peel
import KiwiLean.P25b.SplitContext

/-! R408 §5. Three consecutive blocks with a common idempotent
product are endomorphisms of the same state. The product computation
provides both the initial prescribed placement and the input to the
extension lemma. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {A : State P}
    {d f : α → α} {t : Display P} {V : Finset α} {L M R : Context P}
    {e : Products P}

theorem Render.three (h : Render (Context.fill (L ++ M ++ R) t) A V d)
    (le : Context.prod L = e) (me : Context.prod M = e) (re : Context.prod R = e)
    :
    ∃ (a b c : Arrow A A) (f : α → α),
      Actual e a ∧ Actual e b ∧ Actual e c ∧ Acts L a d ∧
      Acts (L ++ M ++ R) ((a.comp b).comp c) d ∧ Render t A t.labels f ∧
      Disjoint L.labels R.labels ∧ Disjoint (Context.labels (L ++ M ++ R)) t.labels ∧
      (∀ z ∈ R.labels, d z ∈ (a.f ∘ b.f) '' A.S) ∧
      ∀ z ∈ t.labels, d z = ((a.comp b).comp c).f (f z) := by
  rw [Context.fill_append,Context.fill_append] at h
  obtain ⟨B,a,u,l,hl,ld,al⟩ := h.peel
  obtain ⟨C,b,v,m,hm,md,am⟩ := hl.peel
  obtain ⟨D,c,f,r,ht,rd,ar⟩ := hm.peel
  have acta := l.actual
  have actb := m.actual
  have actc := r.actual
  rw [le] at acta
  rw [me] at actb
  rw [re] at actc
  obtain ⟨ab,bc⟩ := acta.states actb
  have cd := (actb.states actc).2
  subst B C D
  rw [Context.labels_fill,Context.labels_fill] at ld al
  rw [Context.labels_fill] at md am
  obtain ⟨lm,rest⟩ := disjoint_union_right.mp ld
  obtain ⟨lr,lt⟩ := disjoint_union_right.mp rest
  obtain ⟨mr,mt⟩ := disjoint_union_right.mp md
  have outer : Acts (L ++ M) (a.comp b) d :=
    l.append m (fun _ _ => rfl) (fun z hz => al z (mem_union_left _ hz)) lm
  have rel (z) (hz : z ∈ R.labels ∪ t.labels) : d z = a.f (b.f (v z)) :=
    (al z (mem_union_right _ hz)).trans (congrArg a.f (am z hz))
  have whole : Acts (L ++ M ++ R) ((a.comp b).comp c) d :=
    outer.append r (fun _ _ => rfl) (fun z hz => rel z (mem_union_left _ hz)) (by
      rw [Context.labels_append]
      exact disjoint_union_left.mpr ⟨lr,mr⟩)
  refine ⟨a,b,c,f,acta,actb,actc,l,whole,ht,lr,?_,?_,?_⟩
  · rw [Context.labels_append,Context.labels_append]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨lt,mt⟩,rd⟩
  · exact fun z hz => ⟨v z,r.into hz,(rel z (mem_union_left _ hz)).symm⟩
  exact fun z hz => (rel z (mem_union_right _ hz)).trans
    (congrArg (a.f ∘ b.f) (ar z hz))

variable {a b c : Arrow A A}

theorem Acts.loop (h : Acts L a d) (eq : Context.prod L = e) (idem : e * e = e) :
    Loop P.G A.F (L.labels.image d) A.S a.f := by
  have act := h.actual
  rw [eq] at act
  have act2 := act.comp act
  rw [idem] at act2
  refine ⟨A.inside,?_,h.real,a.into,?_,act.agree act2⟩
  · rw [coe_image]
    exact h.into.image_subset
  unfold P25a.guard
  rw [coe_image]
  exact h.lift

theorem Acts.start_lift (h : Acts L a d) :
    Lifts A.H (guard A.H (L.labels.image d)) A.S a.f := by
  unfold P25a.guard
  rw [coe_image]
  exact h.lift

theorem Acts.empty_fill (h : Acts L a d) (r : Render t A V f) :
    Render ((L.restrict ∅).fill t) A V (a.f ∘ f) := by
  simpa only [inter_empty,empty_union] using h.fill r ∅ (a.f ∘ f)
    (by simp) (by simp) (fun _ _ => rfl)

#print axioms Render.three
#print axioms Acts.loop
end KiwiLean.P25b
