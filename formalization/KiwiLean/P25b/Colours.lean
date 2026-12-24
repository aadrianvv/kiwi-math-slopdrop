import KiwiLean.P25b.PathFiniteness
import KiwiLean.P25b.UniformSplit

/-! R408 §§2–4. A common colour set at each arity is the disjoint
union of strong tuple orbits over a finite list of states, with a
zero value for incompatible states. -/

noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Classical
set_option autoImplicit false

universe u

structure Base (α : Type u) where
  G : GroupOn α
  pool : Finset α
  cl : Closed G
  ol : Oligo G Set.univ

variable {α : Type u} {P : Base α}

structure State (P : Base α) where
  F : Finset α
  S : Set α
  names : F ⊆ P.pool
  inside : (F : Set α) ⊆ S
  stable : Stable (strong P.G F) S

namespace State
variable {A B C : State P} {n : ℕ}

abbrev H (A : State P) := strong P.G A.F
abbrev Colour (A : State P) (n : ℕ) := Quotient (orbit A.H A.S (Fin n))

instance [Countable α] : Finite (State P) := by
  let U := {X : Set α // Stable (strong P.G P.pool) X}
  let : Finite U := (strong_oligo P.cl P.ol).stable_sets
  let f (A : State P) : P.pool.powerset × U :=
    (⟨A.F,mem_powerset.mpr A.names⟩,⟨A.S,A.stable.sub (strong_mono P.cl A.names)⟩)
  apply Finite.of_injective f
  intro X Y eq
  have a : X.F = Y.F := congrArg (fun z => z.1.val) eq
  have b : X.S = Y.S := congrArg (fun z => z.2.val) eq
  cases X; cases Y; simp_all only

instance [Countable α] : Finite (Colour A n) := by
  let : Finite (Quotient (orbit A.H Set.univ (Fin n))) := (strong_oligo P.cl P.ol).finite _
  apply finite_of_code _ (fun x => Quotient.mk (orbit A.H Set.univ (Fin n))
    (fun i => ⟨(x i).val,Set.mem_univ _⟩))
  intro x y he
  obtain ⟨g,hg,w⟩ := Quotient.exact he
  exact ⟨g,hg,w⟩

end State

abbrev Colours (P : Base α) (n : ℕ) := Option (Σ A : State P, A.Colour n)
abbrev Gauges (P : Base α) := ∀ A : State P, ↥(units P.G A.F A.S)
abbrev Products (P : Base α) := Transfers (Colours P)

variable {A B C : State P} {n : ℕ}

def paint (A : State P) (x : Fin n → A.S) : Colours P n :=
  some ⟨A,Quotient.mk _ x⟩

theorem painted (c : Colours P n) : c = none ∨ ∃ A x, c = paint A x := by
  rcases c with _|⟨A,x⟩
  · exact .inl rfl
  exact .inr ⟨A,x.out,by rw [paint,x.out_eq]⟩

theorem paint_eq {x y : Fin n → A.S} :
    paint A x = paint A y ↔ Moves A.H x y := by
  simp only [paint,Option.some.injEq,Sigma.mk.injEq,heq_eq_eq,true_and]
  exact ⟨Quotient.exact,fun h => Quotient.sound h⟩

/-- An operation on one branch commutes with the input orbit relation. -/
structure Arrow (A B : State P) where
  f : α → α
  into : Set.MapsTo f A.S B.S
  lift : Lifts A.H B.H A.S f

namespace Arrow
variable (a : Arrow A B)

def map (x : Fin n → A.S) (i : Fin n) : B.S := ⟨a.f (x i),a.into (x i).property⟩

theorem respects {x y : Fin n → A.S} (h : Moves A.H x y) :
    Moves B.H (a.map x) (a.map y) := by
  obtain ⟨g,hg,w⟩ := h
  let t (i : Fin n) := (x i).val
  obtain ⟨p,hp,e⟩ := a.lift (univ.image t) (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (x i).property) g hg (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (w i).symm ▸ (y i).property)
  exact ⟨p,hp,fun i => (e _ (mem_image_of_mem t (mem_univ i))).trans
    (congrArg a.f (w i))⟩

def paintMap (q : A.Colour n) : Colours P n := Quotient.lift (fun x => paint B (a.map x))
  (fun _ _ h => paint_eq.mpr (a.respects h)) q

def code : Products P := fun _ c => c.bind (fun z =>
  if h : z.1 = A then a.paintMap (h ▸ z.2) else none)

@[simp] theorem zero : a.code n none = none := rfl

theorem correct (x : Fin n → A.S) : a.code n (paint A x) = paint B (a.map x) := by
  simp only [paint,code,Option.bind_some,↓reduceDIte]
  rfl

theorem wrong (ne : C ≠ A) (x : Fin n → C.S) : a.code n (paint C x) = none := by
  simp only [paint,code,Option.bind_some,ne,↓reduceDIte]

def comp (b : Arrow C A) : Arrow C B :=
  ⟨a.f ∘ b.f,a.into.comp b.into,b.lift.comp a.lift b.into⟩

theorem code_comp (b : Arrow C A) : (a.comp b).code = a.code * b.code := by
  funext n c
  change _ = a.code n (b.code n c)
  rcases painted c with rfl|⟨D,x,rfl⟩
  · rfl
  by_cases eq : D = C
  · subst D
    rw [b.correct,a.correct,(a.comp b).correct]
    rfl
  rw [b.wrong eq,(a.comp b).wrong eq,zero]

theorem code_eq (b : Arrow A B) (h : Agree B.H A.S a.f b.f) : a.code = b.code := by
  funext n c
  rcases painted c with rfl|⟨D,x,rfl⟩
  · rfl
  by_cases eq : D = A
  · subst D
    rw [a.correct,b.correct]
    let t (i : Fin n) := (x i).val
    obtain ⟨g,hg,w⟩ := h (univ.image t) (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (x i).property)
    exact paint_eq.mpr ⟨g,hg,fun i => w _ (mem_image_of_mem t (mem_univ i))⟩
  rw [a.wrong eq,b.wrong eq]

theorem agree (b : Arrow A B) (h : a.code = b.code) : Agree B.H A.S a.f b.f := by
  intro V hv
  let i := V.equivFin
  let x (j : Fin V.card) : A.S := ⟨(i.symm j).val,hv (i.symm j).property⟩
  have eq := congrFun (congrFun h _) (paint A x)
  rw [a.correct,b.correct] at eq
  obtain ⟨g,hg,w⟩ := paint_eq.mp eq
  refine ⟨g,hg,?_⟩
  intro z hz
  have m := w (i ⟨z,hz⟩)
  simpa only [map,x,Equiv.symm_apply_apply] using m

end Arrow
#print axioms Arrow.code_comp
#print axioms Arrow.agree
end KiwiLean.P25b
