import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.ProdSigma

/-!
# R412: the finite list of shape and marker guesses

Enumerate ordinary integer-labelled graphs, two masks (short
edges and discarded edges), a spread exponent, a distortion
trial and the private leaf owners, seam marks and probes.
No table of vertex tags is guessed. Its one seed can be read
from the chosen private leaf of any used vertex.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 850000
open Finset

namespace KiwiLean.R412.Routing.Diagram.Search

abbrev Shape (h : ℕ) :=
  Σ v : Fin (h+1), Σ e : Fin (h+1),
    (Fin e.val → Fin v.val) × (Fin e.val → Fin v.val) × Finset (Fin e.val) ×
      Finset (Fin e.val) × Fin (h+1)

namespace Shape

variable {h : ℕ} (b : Shape h)

abbrev V := Fin b.1.val
abbrev E := Fin b.2.1.val

abbrev short := b.2.2.2.2.1
abbrev deleted := b.2.2.2.2.2.1
abbrev level := b.2.2.2.2.2.2

abbrev Outer := {e : b.E // e ∉ b.short}
abbrev Nodes := (b.V ⊕ ↥(b.deleted)) ⊕ (b.Outer × Bool)
abbrev Seams := b.Outer × Fin 3

abbrev Clues (X : Type) := (b.Nodes → X) × (b.Seams → X) × (b.Seams → X)

theorem sizes : Fintype.card b.Nodes ≤ 4*h ∧ Fintype.card b.Seams ≤ 3*h := by
  have hv : Fintype.card b.V ≤ h := by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ b.1.isLt
  have he : Fintype.card b.E ≤ h := by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ b.2.1.isLt
  have hl : Fintype.card b.Outer ≤ h := (Fintype.card_subtype_le _).trans he
  have hd : Fintype.card ↥(b.deleted) ≤ h := (Fintype.card_subtype_le _).trans he
  constructor
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  rw [Fintype.card_prod,Fintype.card_fin]
  omega

theorem clues_le (X : Type) [Fintype X] : Fintype.card (b.Clues X) ≤
    (Fintype.card X+2)^(10*h) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,← pow_add,← pow_add]
  exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans
    (Nat.pow_le_pow_right (by omega) (by obtain ⟨_,_⟩ := b.sizes; omega))

end Shape

abbrev Guess (h : ℕ) (X : Type) [Fintype X] :=
  Fin (4*Fintype.card X + 1) × (Σ b : Shape h, b.Clues X)

/-- The finite list itself is available as a multiset; any order works. -/
noncomputable def guesses (h : ℕ) (X : Type) [Fintype X] : Finset (Guess h X) := univ

theorem present {h : ℕ} {X : Type} [Fintype X] (g : Guess h X) :
    g ∈ guesses h X := mem_univ _

noncomputable def degree (h : ℕ) := 2 + (Fintype.card (Shape h) + 10*h)

theorem guesses_le (h : ℕ) (X : Type) [Fintype X] :
    (guesses h X).card ≤ (Fintype.card X+2)^(degree h) := by
  let m := Fintype.card X
  have hs : Fintype.card (Shape h) ≤ (m+2)^Fintype.card (Shape h) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [guesses,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,degree,pow_add,
    pow_add (Fintype.card X+2) (Fintype.card (Shape h))]
  apply Nat.mul_le_mul (by nlinarith)
  calc
    _ ≤ ∑ _ : Shape h, (m+2)^(10*h) := sum_le_sum (fun b _ => b.clues_le X)
    _ = Fintype.card (Shape h) * (m+2)^(10*h) := by rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end KiwiLean.R412.Routing.Diagram.Search

/-!
## actual ordered enumeration of all guesses

The host schedule is constant data for a fixed host. Only the
source alphabet is variable. A simple product traversal emits
the owner and measurement words; its length is exactly the
cardinality computed in SearchClues.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 850000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search

variable {A X : Type}

section Words

variable [DecidableEq A] (x : X) (l : List X)

def words : List A → List (A → X)
  | [] => [fun _ => x]
  | a :: t => (l ×ˢ words t).map fun p => Function.update p.2 a p.1

theorem words_length (t : List A) : (words x l t).length = l.length^t.length := by
  induction t with
  | nil => simp [words]
  | cons a t ih => rw [words,List.length_map,List.length_product,ih,List.length_cons,pow_succ']

theorem words_member (hl : ∀ y, y ∈ l) {t : List A} (ht : ∀ a, a ∈ t) (f : A → X) :
    f ∈ words x l t := by
  suffices hh : ∀ r : List A, ∃ g ∈ words x l r, ∀ a ∈ r, g a = f a by
    obtain ⟨g,hg,h⟩ := hh t
    rwa [← show g = f from funext fun a => h a (ht a)]
  intro r
  induction r with
  | nil => exact ⟨_,List.mem_singleton_self _,fun _ h => (List.not_mem_nil h).elim⟩
  | cons a t ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨Function.update g a (f a),List.mem_map.mpr
      ⟨(f a,g),List.mem_product.mpr ⟨hl _,hg⟩,rfl⟩,?_⟩
    intro b hb
    by_cases h : b = a
    · rw [h,Function.update_self]
    rw [Function.update_of_ne h]
    exact he _ ((List.mem_cons.mp hb).resolve_left h)

end Words

structure Stock (h : ℕ) where
  shape : List (Shape h)
  nodes : ∀ b : Shape h, List b.Nodes
  seams : ∀ b : Shape h, List b.Seams
  all : ∀ b, b ∈ shape
  once : shape.Nodup
  pins : ∀ b a, a ∈ nodes b
  cuts : ∀ b j, j ∈ seams b
  pins_len : ∀ b, (nodes b).length = Fintype.card b.Nodes
  cuts_len : ∀ b, (seams b).length = Fintype.card b.Seams

namespace Stock
variable {h : ℕ} (S : Stock h) (x : X) (l : List X)

noncomputable def standard (h : ℕ) : Stock h :=
  ⟨univ.toList,fun _ => univ.toList,fun _ => univ.toList,
    fun _ => mem_toList.mpr (mem_univ _),nodup_toList _,
    fun _ _ => mem_toList.mpr (mem_univ _),fun _ _ => mem_toList.mpr (mem_univ _),
    fun _ => by rw [length_toList,card_univ],fun _ => by rw [length_toList,card_univ]⟩

def row (b : Shape h) : List (Σ s : Shape h, s.Clues X) :=
  let v := words x l (S.seams b)
  (words x l (S.nodes b) ×ˢ (v ×ˢ v)).map (Sigma.mk b)

variable [Fintype X]

def serial : List (Guess h X) :=
  List.finRange (4*Fintype.card X+1) ×ˢ S.shape.flatMap (S.row x l)

theorem complete (hl : ∀ y, y ∈ l) (g : Guess h X) : g ∈ S.serial x l := by
  obtain ⟨n,b,u,a,z⟩ := g
  refine List.mem_product.mpr ⟨List.mem_finRange _,List.mem_flatMap.mpr
    ⟨b,S.all b,List.mem_map.mpr ⟨(u,a,z),List.mem_product.mpr ⟨?_,?_⟩,rfl⟩⟩⟩
  · exact words_member x l hl (S.pins b) u
  exact List.mem_product.mpr ⟨words_member x l hl (S.cuts b) a,
    words_member x l hl (S.cuts b) z⟩

theorem count (hl : l.length = Fintype.card X) :
    (S.serial x l).length = (guesses h X).card := by
  classical
  have hrow (b : Shape h) : (S.row x l b).length = Fintype.card (b.Clues X) := by
    simp only [row,Shape.Clues,List.length_map,List.length_product,words_length,hl,
      S.pins_len,S.cuts_len,Fintype.card_prod,Fintype.card_fun]
  have hsum (r : List (Shape h)) (hr : r.Nodup) :
      (r.flatMap (S.row x l)).length = ∑ b ∈ r.toFinset, Fintype.card (b.Clues X) := by
    induction r with
    | nil => simp
    | cons b r ih =>
      have hn := List.nodup_cons.mp hr
      rw [List.flatMap_cons,List.length_append,hrow,ih hn.2,List.toFinset_cons,
        sum_insert (by simpa using hn.1)]
  have he : S.shape.toFinset = univ := eq_univ_of_forall (fun b => List.mem_toFinset.mpr (S.all b))
  rw [serial,List.length_product,List.length_finRange,hsum _ S.once,he,guesses,card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]

theorem polynomial (hl : l.length = Fintype.card X) :
    (S.serial x l).length ≤ (Fintype.card X+2)^(degree h) :=
  (S.count x l hl).trans_le (guesses_le h X)

end Stock
end KiwiLean.R412.Routing.Diagram.Search

#print axioms KiwiLean.R412.Routing.Diagram.Search.Shape.sizes
#print axioms KiwiLean.R412.Routing.Diagram.Search.guesses_le
#print axioms KiwiLean.R412.Routing.Diagram.Search.words_member
#print axioms KiwiLean.R412.Routing.Diagram.Search.Stock.serial
#print axioms KiwiLean.R412.Routing.Diagram.Search.Stock.complete
#print axioms KiwiLean.R412.Routing.Diagram.Search.Stock.polynomial
