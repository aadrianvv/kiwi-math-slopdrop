import KiwiLean.R412.ClockMemo
import KiwiLean.R412.AdaptiveTape
import KiwiLean.R412.DyadicArray

/-!
# R412: generate all final dyadic partitions from a finite tape

These are the partitions of the computed terminal metric, not the
ones produced while refining the LP point. A separate bounded block
is used for each level and the first acceptable batch is retained.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact
open Shifts Shifts.Exact PrivateGrid Bump.Exact

abbrev Paint (X : Type*) (l M : ℕ) := Fin (l+4) → Fin M → X → X
abbrev Blocks (X : Type*) (l M T : ℕ) := Fin (l+4) → Tape X M T

def resolution {l : ℕ} (j : Fin (l+4)) : ℚ := 2^j.val/8

variable {X : Type*} [Fintype X] [DecidableEq X] {M k T l : ℕ}
    {d : X → X → ℚ} {D : PseudoMetricSpace X} {v : List X}

def paint (d : X → X → ℚ) (v : List X) (hm : 0 < M) (w : Blocks X l M T) :
    Option (Paint X l M) :=
  let f := memo (List.finRange (l+4)) none fun j => takeFirst d (resolution j) v hm (w j)
  if h : ∀ j, (f j).isSome then some (fun j => ((f j).get (h j)).colors) else none

theorem paint_spec (H : Scores d D) (hv : ∀ x, x ∈ v)
    {hm : 0 < M} {w : Blocks X l M T} {c : Paint X l M} (hc : paint d v hm w = some c) :
    ∃ W : Series D l M, W.color = c := by
  let f := fun j => takeFirst d (resolution j) v hm (w j)
  have he (j) (h : (f j).isSome) : f j = some ((f j).get h) := (Option.some_get h).symm
  simp only [paint,memo_eq (fun j : Fin (l+4) => List.mem_finRange j)] at hc
  split at hc
  · next h =>
    obtain rfl := Option.some.inj hc
    refine ⟨⟨hm,_,fun j => ?_⟩,rfl⟩
    have hh := (takeFirst_spec H hv (he j (h j))).1
    have ht : (resolution j:ℝ) = dyadic j := by simp [resolution,dyadic]
    rw [ht] at hh
    exact hh
  contradiction

theorem paint_failure (H : Scores d D) (hv : ∀ x, x ∈ v)
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (l T : ℕ) :
    prob (fun w : Blocks X l (4096*k) T => paint d v hm w = none) ≤
      ((l+4:ℕ):ℝ)*(1/2)^T := by
  let F (i : Fin (l+4)) (w : Blocks X l (4096*k) T) :=
    takeFirst d (resolution i) v hm (w i) = none
  conv_rhs => rw [← Fintype.card_fin (l+4)]
  refine le_trans (prob_mono ?_) (union_estimate F ?_)
  · intro w hw
    by_contra! h
    have he (i) : (takeFirst d (resolution i) v hm (w i)).isSome :=
      Option.isSome_iff_ne_none.mpr (h i)
    simp only [paint,memo_eq (fun j : Fin (l+4) => List.mem_finRange j),dite_eq_left he] at hw
    contradiction
  intro i
  unfold F
  rw [prob_at (fun u : Tape X (4096*k) T => takeFirst d (resolution i) v hm u = none) i]
  exact tape_failure H hv (by unfold resolution; positivity) hk hn hm T

def paintBits (n l M T : ℕ) := (M+5)*n*M*T*(l+4)

theorem card_blocks (X : Type*) [Fintype X] [DecidableEq X] (l M T : ℕ) :
    Fintype.card (Blocks X l M T) = 2^paintBits (Fintype.card X) l M T := by
  simp only [Blocks,Tape,Batch,Trial,Word,Fintype.card_fun,Fintype.card_fin,← pow_mul,
    paintBits]

#print axioms paint_spec
#print axioms paint_failure
#print axioms card_blocks
end KiwiLean.R412.Perturbation.Exact
