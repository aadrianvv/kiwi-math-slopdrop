import KiwiLean.R412.RationalBatches

/-!
# R412: a finite independent batch tape

Deterministically pick the first accepted partition in a block of
T fresh batches, or fail. The usual finite-product argument applies
to the *actual* output, and a successful result still has the full
self-labelling invariant.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Shifts.Exact
open PrivateGrid

variable {X : Type*} [Fintype X] [DecidableEq X] {M k T : ℕ}
    {d : X → X → ℚ} {D : PseudoMetricSpace X} {v : List X} {U : ℚ}

abbrev Tape (X : Type*) (M T : ℕ) := Fin T → Batch X M

def takeFirst (d : X → X → ℚ) (U : ℚ) (v : List X) (hm : 0 < M) (w : Tape X M T) :=
  (List.finRange T).findSome? (fun i => draw d U v hm (w i))

theorem takeFirst_spec (H : Scores d D) (hv : ∀ x, x ∈ v)
    {hm : 0 < M} {w : Tape X M T} {z : Split X M} (hz : takeFirst d U v hm w = some z) :
    Partitions D U M z.colors ∧
    (∀ x y, pdist D x y ≤ (U:ℝ)/(8*M) → z.colors (z.index x) y = z.colors (z.index x) x) ∧
    ∀ i x, z.colors i (z.colors i x) = z.colors i x := by
  obtain ⟨_,i,_,_,he,_⟩ := List.findSome?_eq_some_iff.mp hz
  exact draw_spec H hv (u := w i) he

theorem tape_failure (H : Scores d D) (hv : ∀ x, x ∈ v)
    (hu : 0 < U) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (T : ℕ) :
    prob (fun w : Tape X (4096*k) T => takeFirst d U v hm w = none) ≤ (1/2:ℝ)^T := by
  have he (w : Tape X (4096*k) T) : takeFirst d U v hm w = none ↔
      ∀ i, draw d U v hm (w i) = none := by simp [takeFirst]
  simp_rw [he]
  rw [prob_all (fun u => draw d U v hm u = none),Fintype.card_fin]
  exact pow_le_pow_left₀ (prob_nonneg _) (rejection_ratio _ (draw_half H hv hu hk hn hm)).2 _

#print axioms takeFirst_spec
#print axioms tape_failure
end KiwiLean.R412.Shifts.Exact
