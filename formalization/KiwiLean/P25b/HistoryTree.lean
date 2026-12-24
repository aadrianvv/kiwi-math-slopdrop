import KiwiLean.P25b.HistoryPath
import KiwiLean.P25b.Initial

/-! R408 §6. Attach local records to every node of a normalized
guarded representation. The record at a bifurcation is common to
all its continuations. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Normalize Forward
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {M : Type*} [Monoid M]

theorem chain_empty (xs : List M) (i : ℕ) : (chain xs).seg i i = 1 := by
  simp [chain,List.drop_take]

theorem chain_snoc (xs : List M) (e : M) :
    (chain (xs ++ [e])).seg xs.length (xs.length+1) = e := by
  simp only [chain,List.take_of_length_le (show (xs ++ [e]).length ≤ xs.length + 1 by simp)]
  simp

theorem same_prefix (xs : List M) (e : M) :
    Forward.Agree (chain xs) (chain (xs ++ [e])) xs.length := by
  have h := chain_prefix (xs ++ [e]) xs.length
  simpa only [List.take_left] using h

variable {Q : Finset (Products P)} {ops : Finset (Branch (Colours P))}
    {N : ℕ}

inductive Ink (ops : Finset (Branch (Colours P))) :
    Display P → Stamp Q N → Prop
  | leaf {c a} : Ink ops (.leaf c) a
  | fork {o kids a} (mem : o ∈ ops)
      (d : Bool → Stamp Q N) (link : ∀ b, Step a (d b) (o.edge b))
      (child : ∀ b, Ink ops (kids b) (d b)) :
      Ink ops (.fork o kids) a

def Follows (Q : Finset (Products P)) (t : Display P) (xs : List (Products P)) :=
  ∀ (p : Forward.Path (Products P)) n, Forward.Agree (chain xs) p xs.length →
    (machine P).Walk p t xs.length n → (∀ j, j ≤ n → p.seg j j = 1) → Prefix Q p n

variable {t : Display P} {xs : List (Products P)}

theorem Follows.prefix (h : Follows Q t xs) : Prefix Q (chain xs) xs.length :=
  h _ _ (fun _ _ _ _ => rfl) .stop (fun i _ => chain_empty xs i)

theorem Follows.down {o : Branch (Colours P)} {kids : Bool → Display P}
    (h : Follows Q (.fork o kids) xs) (b : Bool) :
    Follows Q (kids b) (xs ++ [o.edge b]) := by
  intro p n same walk unit
  rw [List.length_append,List.length_singleton] at same walk
  apply h _ _ _ _ unit
  · intro i j ij jn
    exact (same_prefix xs _ i j ij jn).trans (same i j ij (by omega))
  refine .step b ?_ walk
  exact (same xs.length (xs.length+1) (by omega) le_rfl).symm.trans (chain_snoc xs _)

theorem Follows.paint (F : Restricted (Q : Set (Products P)))
    (used : Inputs.Uses ops t) (h : Follows Q t xs) :
    Ink ops t (stamp F h.prefix) := by
  induction used generalizing xs with
  | leaf => exact .leaf
  | @fork o kids mem _ ih =>
    refine .fork mem (fun b => stamp F (h.down b).prefix) ?_ (fun b => ih b (h.down b))
    intro b
    have aux {m} (q : Prefix Q (chain (xs ++ [o.edge b])) m) (eq : m = xs.length+1) :
        Step (stamp F h.prefix) (stamp F q) (o.edge b) := by
      subst m
      have step := stamp_step F h.prefix q (same_prefix xs _)
      rw [chain_snoc] at step
      exact step
    exact aux _ (by simp)

theorem initial_ink {F : Restricted (Q : Set (Products P))} (h : Initial ops Q F t) :
    ∃ a : Stamp Q F.bound, Ink ops t a := by
  have body : Follows Q t [] := fun p n _ walk unit =>
    ⟨unit,(h.2 p n walk unit).1⟩
  exact ⟨_,body.paint F h.1⟩

#print axioms initial_ink
end KiwiLean.P25b.Surgery
