import KiwiLean.P25b.Gauges
import KiwiLean.P25b.Branch
import Mathlib.Data.Fin.Tuple.Basic

/-! R408 §§2–4. A guarded pair of local embeddings determines the
colour of a concatenation. Its two input actions are independent,
including when either input has arity zero. -/
noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Classical
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C D E : State P} {m n : ℕ}

theorem Lifts.relax {G H K : GroupOn α} {T : Set α} {f : α → α}
    (h : Lifts G H T f) (s : H ≤ K) : Lifts G K T f := by
  intro V hv g hg u
  obtain ⟨p,hp,w⟩ := h V hv g hg u
  exact ⟨p,s hp,w⟩

structure Fork (A B C : State P) where
  l : Arrow A C
  r : Arrow B C
  left : Lifts A.H (P25a.fix C.H (r.f '' B.S)) A.S l.f
  right : Lifts B.H (P25a.fix C.H (l.f '' A.S)) B.S r.f

theorem append_move {x x' : Fin m → C.S} {y y' : Fin n → C.S} {g : Equiv.Perm α}
    (a : ∀ i, g (x i) = (x' i).val) (b : ∀ i, g (y i) = (y' i).val) :
    ∀ i, g (Fin.append x y i).val = (Fin.append x' y' i).val := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Fin.append_left] using a j
  | right j => simpa only [Fin.append_right] using b j

theorem tuple_lift {G : GroupOn α} {f : α → α} (l : Lifts A.H G A.S f)
    {x y : Fin m → A.S} (h : Moves A.H x y) :
    ∃ p ∈ G, ∀ i, p (f (x i)) = f (y i) := by
  obtain ⟨g,hg,w⟩ := h
  let t (i : Fin m) := (x i).val
  obtain ⟨p,hp,e⟩ := l (univ.image t) (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (x i).property) g hg (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (w i).symm ▸ (y i).property)
  exact ⟨p,hp,fun i => (e _ (mem_image_of_mem t (mem_univ i))).trans
    (congrArg f (w i))⟩

namespace Fork
variable (p : Fork A B C)

def out (x : Fin m → A.S) (y : Fin n → B.S) :=
  Fin.append (p.l.map x) (p.r.map y)

theorem respects {x x' : Fin m → A.S} {y y' : Fin n → B.S}
    (a : Moves A.H x x') (b : Moves B.H y y') :
    Moves C.H (p.out x y) (p.out x' y') := by
  obtain ⟨g,hg,w⟩ := tuple_lift p.left a
  obtain ⟨f,hf,v⟩ := tuple_lift p.right b
  refine ⟨f*g,C.H.mul_mem hf.1 hg.1,append_move ?_ ?_⟩
  · intro i
    exact (congrArg f (w i)).trans (hf.2 _ (Set.mem_image_of_mem _ (x' i).property))
  intro i
  exact (congrArg f (hg.2 _ (Set.mem_image_of_mem _ (y i).property))).trans (v i)

def pair : A.Colour m → B.Colour n → Colours P (m+n) :=
  Quotient.lift₂ (fun x y => paint C (p.out x y))
    (fun _ _ _ _ a b => paint_eq.mpr (p.respects a b))

def code : Branch (Colours P) where
  edge i := if i then p.l.code else p.r.code
  join _ _ x y := x.bind fun a => y.bind fun b =>
    if h : a.1 = A then
      if k : b.1 = B then p.pair (h ▸ a.2) (k ▸ b.2) else none
    else none

theorem join (x : Fin m → A.S) (y : Fin n → B.S) :
    p.code.join m n (paint A x) (paint B y) = paint C (p.out x y) := by
  simp only [code,paint,Option.bind_some,↓reduceDIte]
  rfl

theorem wrong (x : Fin m → D.S) (y : Fin n → E.S) (bad : ¬(D = A ∧ E = B)) :
    p.code.join m n (paint D x) (paint E y) = none := by
  simp only [code,paint,Option.bind_some]
  split <;> first | rfl | split <;> first | rfl | tauto

def pre (a : Arrow D A) (b : Arrow E B) : Fork D E C where
  l := p.l.comp a
  r := p.r.comp b
  left := (a.lift.comp p.left a.into).relax
    (fun _ h => ⟨h.1,fun _ ⟨_,hz,e⟩ => h.2 _ ⟨_,b.into hz,e⟩⟩)
  right := (b.lift.comp p.right b.into).relax
    (fun _ h => ⟨h.1,fun _ ⟨_,hz,e⟩ => h.2 _ ⟨_,a.into hz,e⟩⟩)

def twist (w : Bool → Gauges P) := p.pre (A.rotate (w true)) (B.rotate (w false))

theorem input (w : Bool → Gauges P) :
    (p.twist w).code = Branch.change (action P) p.code w := by
  apply congrArg₂ Branch.mk
  · funext i
    cases i
    · exact p.r.input _
    exact p.l.input _
  funext m n x y
  change (p.twist w).code.join m n x y =
    p.code.join m n (action P (w true) m x) (action P (w false) n y)
  rcases painted x with rfl|⟨D,s,rfl⟩
  · rfl
  rcases painted y with rfl|⟨E,t,rfl⟩
  · rw [action_paint]
    rfl
  rw [action_paint,action_paint]
  by_cases ok : D = A ∧ E = B
  · obtain ⟨rfl,rfl⟩ := ok
    rw [join,join]
    rfl
  rw [wrong _ _ _ ok,wrong _ _ _ ok]

def SameOutput (q : Fork A B C) :=
  ∀ U V : Finset α, (U : Set α) ⊆ A.S → (V : Set α) ⊆ B.S →
    ∃ g ∈ C.H, (∀ z ∈ U, g (p.l.f z) = q.l.f z) ∧ ∀ z ∈ V, g (p.r.f z) = q.r.f z

theorem code_eq (q : Fork A B C) (h : p.SameOutput q) : p.code = q.code := by
  apply congrArg₂ Branch.mk
  · funext i
    cases i
    · apply p.r.code_eq q.r
      intro V hv
      obtain ⟨g,hg,_,w⟩ := h ∅ V (by simp) hv
      exact ⟨g,hg,w⟩
    apply p.l.code_eq q.l
    intro V hv
    obtain ⟨g,hg,w,_⟩ := h V ∅ hv (by simp)
    exact ⟨g,hg,w⟩
  funext m n x y
  change p.code.join m n x y = q.code.join m n x y
  rcases painted x with rfl|⟨D,s,rfl⟩
  · rfl
  rcases painted y with rfl|⟨E,t,rfl⟩
  · rfl
  by_cases ok : D = A ∧ E = B
  · obtain ⟨rfl,rfl⟩ := ok
    rw [join,join]
    let a (i) := (s i).val
    let b (i) := (t i).val
    obtain ⟨g,hg,w,v⟩ := h (univ.image a) (univ.image b) (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (s i).property) (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (t i).property)
    exact paint_eq.mpr ⟨g,hg,append_move (fun i => w _ (mem_image_of_mem a (mem_univ i)))
      (fun i => v _ (mem_image_of_mem b (mem_univ i)))⟩
  rw [wrong _ _ _ ok,wrong _ _ _ ok]

end Fork
#print axioms Fork.code_eq
#print axioms Fork.input
end KiwiLean.P25b
