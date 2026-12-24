import KiwiLean.P25b.Slice

/-! R408 §7. Both directions of the interpretation of a reading.
Every diagram admits a reading of all its points, and every reading
represents actual points in the indicated ambient orbit. -/

namespace KiwiLean.P25b.Decode
open Finset Normalize
set_option autoImplicit false

universe u v
variable {α : Type u} [DecidableEq α] {P : Base α}
    {X : Type v} {l : α → X} {N D : ℕ} {K : Type*}
    {B : Alphabet K (Colours P)} {x y : Diagram N D K X}
    {t s : Display P}

def Semantics (B : Alphabet K (Colours P)) (l : α → X) (x : Diagram N D K X)
    (t : Display P) :=
  ∀ {A V d}, Render t A V d →
    (∃ (w : List X) (n : ℕ) (c : Colours P n), Read B x w c ∧ Slice A V d l true w c) ∧
    ∀ {w n} {c : Colours P n}, Read B x w c → Slice A V d l false w c

namespace Semantics
variable {h j : Tag N D} {a : K}

theorem point {c : Colours P 1} {z : α} (value : B.atom a = some c) :
    Semantics B l (.leaf h.priority ((h,a),some (l z))) (.leaf (some (c,z))) := by
  intro A V d r
  cases r with
  | atom _ _ _ mem =>
    refine ⟨⟨_,_,_,.one value,Slice.point true l mem⟩,?_⟩
    intro w n c read
    cases read with
    | one eq =>
      cases Option.some.inj (eq.symm.trans value)
      exact Slice.point false l mem

theorem pass {L : Context P} (empty : L.labels = ∅)
    (edge : B.edge a true = Context.prod L) (sub : Semantics B l x t) :
    Semantics B l (.fork h.priority ((h,a),none) x (.leaf j.priority ((j,a),none)))
      (L.fill t) := by
  intro A V d r
  obtain ⟨C,p,f,act,tr,_,hole⟩ := r.peel
  have cov : V = t.labels := by rw [←r.labels,Context.labels_fill,empty,empty_union]
  subst V
  have actual : Actual (B.edge a true) p := edge.symm ▸ act.actual
  obtain ⟨⟨w,n,c,read,sl⟩,sound⟩ := sub tr
  refine ⟨⟨_,_,_,.single true read,sl.map actual hole⟩,?_⟩
  intro v m z rd
  cases rd with
  | single b child =>
    cases b
    · cases child
    exact (sound child).map actual hole
  | both _ _ child => cases child

theorem fork (rigid : ∀ b, B.elastic a b = false) (sl : Semantics B l x t)
    (sr : Semantics B l y s) :
    Semantics B l (.fork h.priority ((h,a),none) x y)
      (.fork (B.node a) (fun b => if b then t else s)) := by
  intro A V d r
  generalize eq : B.node a = o at r
  cases r with
  | fork p _ cov _ left right up down =>
    obtain ⟨⟨w,n,c,rw',sw⟩,first⟩ := sl left
    obtain ⟨⟨v,m,z,rv,sv⟩,last⟩ := sr right
    refine ⟨⟨_,_,_,.both rigid rw' rv,?_⟩,?_⟩
    · rw [eq]
      exact Slice.join p sw sv cov up down
    intro u k e rd
    cases rd with
    | single b child =>
      cases b
      · have act : Actual (B.edge a false) p.r := by
          rw [Alphabet.edge,eq]
          exact .inl rfl
        exact ((last child).map act down).mono (by rw [cov]; exact subset_union_right)
      have act : Actual (B.edge a true) p.l := by
        rw [Alphabet.edge,eq]
        exact .inl rfl
      exact ((first child).map act up).mono (by rw [cov]; exact subset_union_left)
    | both _ r₁ r₂ =>
      rw [eq]
      exact Slice.join p (first r₁) (last r₂) cov up down

end Semantics
#print axioms Semantics.pass
#print axioms Semantics.fork
end KiwiLean.P25b.Decode
