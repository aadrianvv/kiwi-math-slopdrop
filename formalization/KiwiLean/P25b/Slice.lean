import KiwiLean.P25b.Peel
import KiwiLean.P25b.DecodeRead

/-! R408 §7. A section of a tuple in plane order. Keep the actual list
of original points as well as their ambient positions and labels.
The flag requests a covering enumeration when reading every leaf. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u v
variable {α : Type u} {P : Base α} {A B C : State P}
    {d f g : α → α} {U V W : Finset α} {X : Type v} {l : α → X}
    {n m : ℕ} {w v : List X} {c : Colours P n} {z : Colours P m} {b : Bool}

def Slice (A : State P) (V : Finset α) (d : α → α) (l : α → X)
    (b : Bool) (w : List X) {n : ℕ} (c : Colours P n) :=
  ∃ (x : Fin n → α) (y : Fin n → A.S), (∀ i, x i ∈ V) ∧
    (b = true → ∀ u ∈ V, ∃ i, x i = u) ∧ (∀ i, (y i).val = d (x i)) ∧
    w = List.ofFn (l ∘ x) ∧ c = paint A y

namespace Slice

theorem point [DecidableEq α] (b : Bool) (l : α → X) {x : α} (hx : d x ∈ A.S) :
    Slice A {x} d l b [l x] (paint A (fun _ : Fin 1 => ⟨d x,hx⟩)) :=
  ⟨fun _ => x,fun _ => ⟨d x,hx⟩,fun _ => mem_singleton_self _,
    fun _ _ h => ⟨0,(mem_singleton.mp h).symm⟩,fun _ => rfl,by simp,rfl⟩

theorem map {a : Arrow A B} {p : Products P} (s : Slice A U f l b w c) (h : Actual p a)
    (eq : ∀ x ∈ U, d x = a.f (f x)) : Slice B U d l b w (p n c) := by
  obtain ⟨x,y,inU,all,xy,rfl,rfl⟩ := s
  exact ⟨x,a.map y,inU,all,fun i => (congrArg a.f (xy i)).trans (eq _ (inU i)).symm,
    rfl,h.paint y⟩

theorem mono (s : Slice A U d l false w c) (inc : U ⊆ V) : Slice A V d l false w c := by
  obtain ⟨x,y,inU,_,xy,rfl,rfl⟩ := s
  exact ⟨x,y,fun i => inc (inU i),by simp,xy,rfl,rfl⟩

theorem join [DecidableEq α] (p : Fork A B C) (a : Slice A U f l b w c)
    (e : Slice B W g l b v z) (cov : V = U ∪ W)
    (left : ∀ x ∈ U, d x = p.l.f (f x)) (right : ∀ x ∈ W, d x = p.r.f (g x)) :
    Slice C V d l b (w ++ v) (p.code.join n m c z) := by
  obtain ⟨x,y,inU,allU,xy,rfl,rfl⟩ := a
  obtain ⟨x',y',inW,allW,xy',rfl,rfl⟩ := e
  subst V
  refine ⟨Fin.append x x',p.out y y',?_,?_,?_,?_,p.join y y'⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact mem_union_left _ (inU j)
    | right j => rw [Fin.append_right]; exact mem_union_right _ (inW j)
  · intro full u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨i,rfl⟩ := allU full _ h
      exact ⟨_,Fin.append_left x x' i⟩
    obtain ⟨i,rfl⟩ := allW full _ h
    exact ⟨_,Fin.append_right x x' i⟩
  · intro i
    cases i using Fin.addCases with
    | left j =>
      rw [Fork.out,Fin.append_left,Fin.append_left]
      exact (congrArg p.l.f (xy j)).trans (left _ (inU j)).symm
    | right j =>
      rw [Fork.out,Fin.append_right,Fin.append_right]
      exact (congrArg p.r.f (xy' j)).trans (right _ (inW j)).symm
  rw [List.ofFn_add]
  congr 2
  · funext i
    exact congrArg l (Fin.append_left x x' i).symm
  funext i
  exact congrArg l (Fin.append_right x x' i).symm

/-- A comparison of the two words, with equality of their *whole*
orbit colours, gives an ambient move increasing each original label. -/
theorem match_labels {k : α → X} {r : X → X → Prop}
    (s : Slice A U d l true w c) (t : Slice B V f k false v c)
    (rel : List.Forall₂ r w v) :
    ∃ h ∈ P.G, ∀ u ∈ U, ∃ z ∈ V, h (d u) = f z ∧ r (l u) (k z) := by
  obtain ⟨x,y,_,all,xy,rfl,rfl⟩ := s
  obtain ⟨u,v,sub,_,uv,rfl,eq⟩ := t
  have ab := congrArg Sigma.fst (Option.some.inj eq)
  change A = B at ab
  subst B
  obtain ⟨h,hh,move⟩ := paint_eq.mp eq
  refine ⟨h,(residual_le (P.cl.fix _) hh).1,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := all rfl z hz
  refine ⟨u i,sub i,by rw [← xy,← uv]; exact move i,?_⟩
  have m := rel.get (i := i.val) (by simp) (by simp)
  rw [List.get_ofFn,List.get_ofFn] at m
  exact m

end Slice
#print axioms Slice.match_labels
end KiwiLean.P25b
