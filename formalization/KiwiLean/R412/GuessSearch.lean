import KiwiLean.R412.GuessCode
import KiwiLean.R412.GuessResult

/-!
# R412: the complete finite list of compiled guessing procedures

One round uses the product of the actual finite tape types,
one per candidate. The one-step executable state transition
advances only unfinished guesses. Each payload has a measured
rational expansion in the same units. If any candidate has
the geometric guarantee K, every finished run returns a valid
subdivision whose measured expansion is at most K.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run PrivateGrid

variable {V V₀ E₀ : Type} {H : Diagram V₀ E₀} [Fintype V] [DecidableEq V]
  [Fintype E₀] [DecidableEq E₀]

namespace Code

def Wins (C : Code V H) (g : Adj V) (K : ℝ) :=
  ∀ u, C.run g u ≠ none → ∃ z, C.run g u = some (some z) ∧ (z.2:ℝ) ≤ K

end Code

namespace Deck

variable {I : Type*} [Fintype I] [DecidableEq I] (C : I → Code V H) (g : Adj V)
    (l : List I)

abbrev Block := ∀ i, (C i).Tape

def run (n : ℕ) (w : Fin n → Block C) := Arena.read (fun i => (C i).run g) l n w

def step := Arena.tick (fun i => (C i).run g)

def bits := ∑ i, (C i).words

omit [Fintype V] [DecidableEq V] [Fintype E₀] [DecidableEq E₀] in
theorem cardinal : Fintype.card (Block C) = 2^(bits C) := by
  rw [Fintype.card_pi]
  simp only [Code.cardinal,bits,Finset.prod_pow_eq_pow_sum]

theorem remaining (n : ℕ) :
    prob (fun w => run C g l n w = none) ≤ Fintype.card I * (7/8:ℝ)^n :=
  Arena.deadline _ l (fun i => (C i).retry g) n

theorem expected :
    ∃ t : ℝ, HasSum (fun n => prob (fun w => run C g l n w = none)) t ∧
      t ≤ 8*Fintype.card I :=
  Arena.expected_rounds _ l (fun i => (C i).retry g)

variable {l} {G : SimpleGraph V} (hg : Represents g G) (hc : G.Connected)

include hg hc

omit [Fintype I] [DecidableEq I] in
theorem verified {n : ℕ} {w : Fin n → Block C} {p : Proposal V × ℚ}
    (h : run C g l n w = some (some p)) :
    p.1.Valid H G p.2 := by
  obtain ⟨i,_,_,he⟩ := Arena.source (fun i => (C i).run g) h
  exact (C i).sound g hg hc he

omit [Fintype I] [DecidableEq I] in
theorem measured_best {i : I} (hi : i ∈ l) {K : ℝ} (hK : (C i).Wins g K)
    {n : ℕ} {w : Fin n → Block C} (h : run C g l n w ≠ none) :
    ∃ p, run C g l n w = some (some p) ∧ p.1.Valid H G p.2 ∧ (p.2:ℝ) ≤ K := by
  obtain ⟨p,hp,hq⟩ := Arena.witness (fun i => (C i).run g) hi hK h
  exact ⟨p,hp,verified C g hg hc hp,hq⟩

#print axioms cardinal
#print axioms expected
#print axioms measured_best
end Deck
end KiwiLean.R412.Routing
