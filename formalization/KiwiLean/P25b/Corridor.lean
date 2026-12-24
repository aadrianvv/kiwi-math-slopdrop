import KiwiLean.P25b.PicturePaths
import KiwiLean.P25b.Semantics

/-! R408 §§6–7. The true-level paths in the priority diagram inherit
the span certificates of the recorded tree. A dummy leaf on a unary
node contributes the identity and stays at its parent's level. -/

namespace KiwiLean.P25b.Surgery
open Decode Normalize
set_option autoImplicit false

universe u v
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {X : Type v} {N D : ℕ} {K : Type*}
    {B : Alphabet K (Colours P)} {x y : Diagram N D K X}
    {a b c : Stamp Q N} {h j : Tag N D} {s : K}

structure Corridor (B : Alphabet K (Colours P)) (x : Diagram N D K X) (a : Stamp Q N) : Prop where
  level : (tag x).level = a.level
  follow : ∀ {k z g}, Band B.edge k x z g → z.level = k →
    k ≤ a.level ∧ ((g = 1 ∧ a.level = k) ∨ ∃ b : Stamp Q N, b.level = k ∧ Span a b k g)

namespace Corridor

theorem leaf {q : Option X} (level : h.level = a.level) :
    Corridor B (.leaf h.priority ((h,s),q)) a := by
  refine ⟨level,?_⟩
  intro k z g path eq
  cases path with
  | here =>
    have e := level.symm.trans eq
    exact ⟨e.ge,.inl ⟨rfl,e⟩⟩

theorem step (p : Corridor B x b) {k : Fin N} {z : Tag N D} {g f : Products P}
    (path : Band B.edge k x z g) (eq : z.level = k) (high : k ≤ a.level)
    (link : Step a b f) : ∃ c : Stamp Q N, c.level = k ∧ Span a c k (f*g) := by
  obtain ⟨hi,next⟩ := p.follow path eq
  have u := link k high hi
  rcases next with ⟨rfl,same⟩|⟨c,ck,span⟩
  · exact ⟨_,same,by rwa [mul_one]⟩
  exact ⟨_,ck,u.trans span⟩

theorem fork (level : h.level = a.level) (l : Corridor B x b) (r : Corridor B y c)
    (left : Step a b (B.edge s true)) (right : Step a c (B.edge s false)) :
    Corridor B (.fork h.priority ((h,s),none) x y) a := by
  refine ⟨level,?_⟩
  intro k z g path eq
  cases path with
  | here =>
    have e := level.symm.trans eq
    exact ⟨e.ge,.inl ⟨rfl,e⟩⟩
  | down dir hi sub =>
    have high := hi.trans level.le
    refine ⟨high,.inr ?_⟩
    cases dir
    · exact r.step sub eq high right
    exact l.step sub eq high left

theorem pass (level : h.level = a.level) (dummy : j.level = a.level)
    (l : Corridor B x b) (link : Step a b (B.edge s true)) (unit : B.edge s false = 1) :
    Corridor B (.fork h.priority ((h,s),none) x (.leaf j.priority ((j,s),none))) a := by
  refine ⟨level,?_⟩
  intro k z g path eq
  cases path with
  | here =>
    have e := level.symm.trans eq
    exact ⟨e.ge,.inl ⟨rfl,e⟩⟩
  | down dir hi sub =>
    have high := hi.trans level.le
    refine ⟨high,?_⟩
    cases dir
    · cases sub with
      | here =>
        exact .inl ⟨(mul_one _).trans unit,dummy.symm.trans eq⟩
    exact .inr (l.step sub eq high link)

theorem link {i : Bool} (p : Corridor B x b) (edge : Edge h (tag x))
    (level : h.level = a.level) (flag : (tag x).head = B.elastic s i)
    (sync : B.elastic s i = true → b.level = a.level)
    (step : Step a b (B.edge s i)) :
    Link B h s i x := by
  refine ⟨edge,flag,fun hel => p.level.trans ((sync hel).trans level.symm),?_⟩
  intro hel z g path eq
  obtain ⟨hi,next⟩ := p.follow path eq
  rcases next with ⟨rfl,_⟩|⟨c,ck,span⟩
  · exact mul_one _
  exact (step _ level.le hi).absorb span level.symm ((sync hel).trans level.symm) ck

end Corridor
#print axioms Corridor.link
end KiwiLean.P25b.Surgery
