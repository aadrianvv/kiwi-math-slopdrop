import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace KiwiLean.Wave53_1
variable {X : Type*}

/-- Two transition functions, one for each letter. -/
abbrev Automaton (X : Type*) := Bool → X → X

def follow (A : Automaton X) (w : List Bool) (x : X) : X :=
  w.foldl (fun a b => A b a) x

@[simp] theorem follow_nil (A : Automaton X) (x : X) : follow A [] x=x := rfl

@[simp] theorem follow_cons (A : Automaton X) (a : Bool) (w : List Bool) (x : X) :
    follow A (a::w) x=follow A w (A a x) := rfl

theorem follow_append (A : Automaton X) (w v : List Bool) (x : X) :
    follow A (w++v) x=follow A v (follow A w x) := by
  simp [follow,List.foldl_append]

theorem follow_relabel {Y : Type*} (e : X ≃ Y) (A : Automaton X)
    (w : List Bool) (x : X) :
    follow (fun b y => e (A b (e.symm y))) w (e x) = e (follow A w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp only [follow_cons,Equiv.symm_apply_apply,ih]

/-- Equality-block transitions are well-defined precisely when left labels
and equal colours force equal successor labels along the anchored chains. -/
def Consistent {V Q : Type*} (src dst : V → Q) (color : V → Bool) : Prop :=
  ∀ i j, (color i,src i)=(color j,src j) → dst i=dst j

theorem consistent_of_realization {V : Type*} (A : Automaton X)
    {src dst : V → X} {color : V → Bool}
    (h : ∀ i,A (color i) (src i)=dst i) :
    Consistent src dst color := by
  intro i j eq
  have e₁ : color i=color j := congrArg Prod.fst eq
  have e₂ : src i=src j := congrArg Prod.snd eq
  rw [←h i,←h j,e₁,e₂]

/-- The forced entries on the image of the distinct (letter, source) keys. -/
noncomputable def forced {V Q : Type*} (src dst : V → Q) (color : V → Bool) :
    Set.range (fun i => (color i,src i)) → Q :=
  fun k => dst (Classical.choose k.property)

theorem forced_apply {V Q : Type*} (src dst : V → Q) (color : V → Bool)
    (h : Consistent src dst color) (i : V) :
    forced src dst color ⟨(color i,src i),⟨i,rfl⟩⟩=dst i :=
  h _ i (Classical.choose_spec (show (color i,src i)∈Set.range (fun j => (color j,src j)) from ⟨i,rfl⟩))


/-- Functions prescribed on a set of transition keys are parametrized by
their unrestricted values on its complement. -/
noncomputable def extendEntries {K X : Type*} (P : Set K) (val : P → X) :
    {f : K → X // ∀ p : P, f p.val=val p} ≃ ((Pᶜ : Set K) → X) := by
  classical
  refine ⟨fun f p => f.val p.val,fun g => ⟨fun k => if h : k∈P then val ⟨k,h⟩ else g ⟨k,h⟩,?_⟩,?_,?_⟩
  · intro p
    simp [p.property]
  · intro f
    apply Subtype.ext
    funext k
    by_cases h : k∈P
    · simp [h,f.property ⟨k,h⟩]
    · simp [h]
  · intro g
    funext k
    simp [show k.val∉P from k.property]

theorem forced_iff {V K X : Type*} (src : V → K) (dst : V → X)
    (f : K → X) (consistent : ∀ i j, src i=src j → dst i=dst j) :
    (∀ i, f (src i)=dst i) ↔
      ∀ k : Set.range src, f k.val=dst (Classical.choose k.property) := by
  constructor
  · intro h k
    exact (congrArg f (Classical.choose_spec k.property).symm).trans (h _)
  · intro h i
    let k : Set.range src := ⟨src i,⟨i,rfl⟩⟩
    exact (h k).trans (consistent _ _ (Classical.choose_spec k.property))

theorem forced_card {V K X : Type*} [Fintype K] [Fintype X] [DecidableEq X]
    (src : V → K) (dst : V → X) (consistent : ∀ i j, src i=src j → dst i=dst j) :
    letI := Fintype.ofFinite (Set.range src)
    letI := Fintype.ofFinite {f : K → X // ∀ i, f (src i)=dst i}
    Fintype.card {f : K → X // ∀ i, f (src i)=dst i} =
      (Fintype.card X)^(Fintype.card K-Fintype.card (Set.range src)) := by
  classical
  let _ : Fintype (Set.range src) := Fintype.ofFinite _
  let _ : Fintype ((Set.range src)ᶜ : Set K) := Fintype.ofFinite _
  let _ : Fintype {f : K → X // ∀ i, f (src i)=dst i} := Fintype.ofFinite _
  let e := (Equiv.subtypeEquivRight (fun f => forced_iff src dst f consistent)).trans
    (extendEntries (Set.range src) (fun k => dst (Classical.choose k.property)))
  have sum := Fintype.card_congr (Equiv.Set.sumCompl (Set.range src))
  rw [Fintype.card_sum] at sum
  rw [Fintype.card_congr e,Fintype.card_fun]
  congr 1
  omega

#print axioms follow_relabel
#print axioms forced_card
end KiwiLean.Wave53_1
