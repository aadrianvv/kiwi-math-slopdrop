import KiwiLean.R412.SearchFiniteQRange
import KiwiLean.R412.RationalRanges

/-! Addressed lower/upper endpoint and wall queries coincide with the
original rational finite-set operations. The minimum need not lie below
the fallback: the fallback is consulted only for an empty record list. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α : Type}

theorem extreme_low {S : Finset α} (z : Unit→Fraction×ℕ) (f : α→Fraction×ℕ) (v : List α)
    (H : ∀u,u∈v ↔ u∈S) (F : ∀u∈v,(f u).1.valid) :
    (extreme false z f v).1.read=
      if s:S.Nonempty then S.inf' s (fun a=>(f a).1.read) else (z ()).1.read := by
  classical
  cases v with
  | nil=>
    have h : ¬S.Nonempty := fun ⟨x,hx⟩=>List.not_mem_nil ((H x).mpr hx)
    rw [dite_eq_right h];rfl
  | cons i l=>
    have hs : S.Nonempty:=⟨i,(H i).mp List.mem_cons_self⟩
    rw [dite_eq_left hs]
    obtain ⟨j,hj,e,Q⟩:=extreme_nonempty false z f i l F
    apply le_antisymm
    · apply Finset.le_inf';intro a ha;exact Q a ((H a).mpr ha)
    rw [e];exact Finset.inf'_le _ ((H j).mp hj)

theorem extreme_high {S : Finset α} (z : Unit→Fraction×ℕ) (f : α→Fraction×ℕ) (v : List α)
    (H : ∀u,u∈v ↔ u∈S) (F : ∀u∈v,(f u).1.valid) :
    (extreme true z f v).1.read=
      if s:S.Nonempty then S.sup' s (fun a=>(f a).1.read) else (z ()).1.read := by
  classical
  cases v with
  | nil=>
    have h : ¬S.Nonempty := fun ⟨x,hx⟩=>List.not_mem_nil ((H x).mpr hx)
    rw [dite_eq_right h];rfl
  | cons i l=>
    have hs : S.Nonempty:=⟨i,(H i).mp List.mem_cons_self⟩
    rw [dite_eq_left hs]
    obtain ⟨j,hj,e,Q⟩:=extreme_nonempty true z f i l F
    apply le_antisymm
    · rw [e];exact Finset.le_sup' (fun a=>(f a).1.read) ((H j).mp hj)
    apply Finset.sup'_le;intro a ha;exact Q a ((H a).mpr ha)

def wallWire (f : α→Fraction×ℕ) (cap : Fraction) (l : List α) :=
  let v:=extreme false (fun _=>(cap,1)) f l;let w:=lowQ cap v.1
  (w.1,v.2+w.2+3)

theorem extreme_holds (h : Bool) (z : Unit→Fraction×ℕ) (f : α→Fraction×ℕ) (l : List α)
    (P : Fraction→Prop) (Z : P (z ()).1) (F : ∀i∈l,(f i).1.valid ∧ P (f i).1) :
    P (extreme h z f l).1 := by
  cases l with
  | nil=>exact Z
  | cons i l=>
    obtain ⟨x,hx,e,_⟩:=extreme_nonempty h z f i l (fun a ha=>(F a ha).1)
    rw [e];exact (F x hx).2

theorem wallWire_read {S : Finset α} (x : α) (f : α→Fraction×ℕ) (d : α→α→ℚ)
    (cap : Fraction) (ok : cap.valid) (v : List α) (H : ∀u,u∈v ↔ u∈S)
    (F : ∀u∈v,(f u).1.valid) (D : ∀u,(f u).1.read=d x u) :
    (wallWire f cap v).1.read=Bump.Exact.wallQ d S cap.read x := by
  have E:=extreme_low (S:=S) (fun _=>(cap,1)) f v H F
  have V:=extreme_holds false (fun _=>(cap,1)) f v Fraction.valid ok (fun i hi=>⟨F i hi,F i hi⟩)
  change (lowQ _ _).1.read=_
  rw [(lowQ_read ok V).1,E,show (fun i=>(f i).1.read)=d x from funext D]
  unfold Bump.Exact.wallQ;split <;>simp_all

#print axioms extreme_low
#print axioms extreme_high
#print axioms wallWire_read
end KiwiLean.R412.BitWork
