import KiwiLean.R404.Dec26UncrossOpposite
import Mathlib.Data.Finset.Max

/-! Whole lower-orthant law of opposite physical-bank reads.
The lower ends on the two banks can be fixed independently, anywhere
on their walls, and the two upper ends are free parameters. Equal
endpoints, overlapping paths and a common vertex are all allowed. -/
namespace KiwiLean.R404.Triangular.Drive.BankMeet
open Set
open scoped Classical
noncomputable section

theorem min_contacts {a b l h s t u v:ℤ} {G:Set Site}
    (wide:a<b)(tall:l<h)(sub:G⊆latticeAxisRectangle a b l h)
    (first:Walk G (a,s) (b,t)) (second:Walk G (a,u) (b,v)) :
    Walk G (a,min s u) (b,min t v) := by
  rcases lt_trichotomy s u with sw|rfl|uw
  · rcases le_or_gt t v with tv|vt
    · simpa only [min_eq_left sw.le,min_eq_left tv] using first
    simpa only [min_eq_left sw.le,min_eq_right vt.le] using opposite_order_join wide tall sub first second sw vt
  · rcases le_total t v with tv|vt
    · simpa only [min_self,min_eq_left tv] using first
    simpa only [min_self,min_eq_right vt] using second
  rcases le_or_gt v t with vt|tv
  · simpa only [min_eq_right uw.le,min_eq_right vt] using second
  simpa only [min_eq_right uw.le,min_eq_left tv.le] using opposite_order_join wide tall sub second first uw tv

def lowerEvent (G:Set Site)(a b s₀ t₀ p q:ℤ):Prop:=
  ∃s∈Icc s₀ p,∃t∈Icc t₀ q,Walk G (a,s) (b,t)

theorem lower_mono {G:Set Site}{a b s₀ t₀ p q P Q:ℤ}
    (pP:p ≤ P)(qQ:q ≤ Q):lowerEvent G a b s₀ t₀ p q → lowerEvent G a b s₀ t₀ P Q := by
  rintro ⟨x,hx,y,hy,path⟩
  exact ⟨x,⟨hx.1,hx.2.trans pP⟩,y,⟨hy.1,hy.2.trans qQ⟩,path⟩

theorem paired_lower_iff {a b l h s₀ t₀ p q P Q:ℤ}{G:Set Site}
    (wide:a<b)(tall:l<h)(sub:G⊆latticeAxisRectangle a b l h) :
    (lowerEvent G a b s₀ t₀ p q ∧ lowerEvent G a b s₀ t₀ P Q) ↔
      lowerEvent G a b s₀ t₀ (min p P) (min q Q) := by
  constructor
  · rintro ⟨⟨s,hs,t,ht,f⟩,⟨u,hu,v,hv,g⟩⟩
    exact ⟨_,⟨le_min hs.1 hu.1,min_le_min hs.2 hu.2⟩,_,
      ⟨le_min ht.1 hv.1,min_le_min ht.2 hv.2⟩,min_contacts wide tall sub f g⟩
  intro H
  exact ⟨lower_mono (min_le_left ..) (min_le_left ..) H,lower_mono (min_le_right ..) (min_le_right ..) H⟩

theorem finite_meet {ι:Type*} (F:Finset ι)(ne:F.Nonempty)(p q:ι→ℤ):
    ∃ i∈F, ∃j∈F, ∀ {a b l h s₀ t₀:ℤ}{G:Set Site}, a<b → l<h →
      G⊆latticeAxisRectangle a b l h →
      ((∀e∈F,lowerEvent G a b s₀ t₀ (p e) (q e)) ↔ lowerEvent G a b s₀ t₀ (p i) (q j)) := by
  classical
  obtain ⟨i,hi,pi⟩:=F.exists_min_image p ne
  obtain ⟨j,hj,qj⟩:=F.exists_min_image q ne
  refine ⟨i,hi,j,hj,?_⟩
  intro a b l h s₀ t₀ G wide tall sub
  constructor
  · intro all
    simpa only [min_eq_left (pi j hj),min_eq_right (qj i hi)] using
      (paired_lower_iff wide tall sub).mp (And.intro (all i hi) (all j hj))
  exact fun H e he=>lower_mono (pi _ he) (qj _ he) H

#print axioms min_contacts
#print axioms finite_meet
end
end KiwiLean.R404.Triangular.Drive.BankMeet
