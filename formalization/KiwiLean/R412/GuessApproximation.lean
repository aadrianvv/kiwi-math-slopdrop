import KiwiLean.R412.GuessSearch
import KiwiLean.R412.OptimumGuess
import KiwiLean.R412.Flatten

/-!
# R412: the selected offer versus the true infimum

The coverage hypothesis below is the seam with geometric
preprocessing. It asks for a candidate for each successful
bounded integer guess, not for an attained minimizer. No
property is required of the other guesses. In particular
coverage is not a hypothesis of the retry bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Stretch.Cone.Run PrivateGrid Filter Topology

variable {V E X : Type} {H : Diagram V E} {G : SimpleGraph X}

theorem Proposal.Valid.admits [Fintype V] [Fintype E] {p : Proposal X} {q : ℚ}
    (h : p.Valid H G q) : H.Admits G q :=
  h.2.1.admissible h.2.2.1 h.2.2.2.1 h.2.2.2.2

namespace Deck

variable {I : Type*} (C : I → Code X H) (g : Adj X) (l : List I)
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

def Covers (G : SimpleGraph X) (A : ℝ) (k : ℕ) :=
  ∀ D : ℕ, 1 ≤ D → D ≤ 4*Fintype.card X → H.Scaled G D →
    ∃ i ∈ l, (C i).Wins g (A*(D:ℝ)*Real.log (2*(Fintype.card X:ℝ))^k)

def Scores (G : SimpleGraph X) (A : ℝ) (k : ℕ) {n : ℕ} (w : Fin n → Block C) :=
  ∃ p, run C g l n w = some (some p) ∧ p.1.Valid H G p.2 ∧
    H.Admits G p.2 ∧ H.optimum G ≤ (p.2:ℝ) ∧
    (p.2:ℝ) ≤ 2*A*H.optimum G*Real.log (2*(Fintype.card X:ℝ))^k

variable [Fintype V] [Nontrivial X] [Nonempty E]
    {A : ℝ} {k : ℕ} (hA : 0 ≤ A) (hH : H.Whole) (hg : Represents g G) (hc : G.Connected)
    (cov : Covers C g l G A k)
include hA hH hg hc cov

theorem approximation {n : ℕ} {w : Fin n → Block C} (h : run C g l n w ≠ none) :
    Scores C g l G A k w := by
  obtain ⟨_,_,D,hD,hU,hd,⟨R⟩⟩ := Diagram.optimum_guess hH hc
  obtain ⟨i,hi,hw⟩ := cov D hD hU R
  obtain ⟨p,hp,hv,hq⟩ := measured_best C g hg hc hi hw h
  have ha := hv.admits
  have h₁ : 1 ≤ Fintype.card X := Fintype.card_pos
  have hl : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast h₁
  have hlog : 0 ≤ Real.log (2*(Fintype.card X : ℝ)) := Real.log_nonneg (by linarith)
  have hle : BddBelow {c | H.Admits G c} := ⟨1,fun _ h' => Diagram.Admits.one_le h' hc⟩
  refine ⟨p,hp,hv,ha,csInf_le hle ha,hq.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hlog _)
  exact (mul_le_mul_of_nonneg_left hd hA).trans_eq (by ring)

variable [Fintype I] [DecidableEq I]

theorem successful_rounds :
    let tail := fun n => prob (fun w : Fin n → Block C => ¬ Scores C g l G A k w)
    (∀ n, tail n ≤ Fintype.card I * (7/8:ℝ)^n) ∧
    Tendsto tail atTop (𝓝 0) ∧
    ∃ t : ℝ, HasSum tail t ∧ t ≤ 8*Fintype.card I := by
  intro tail
  have he : tail = (fun n => prob (fun w => run C g l n w = none)) := by
    funext n
    apply congrArg prob
    funext w
    apply propext
    constructor
    · exact fun h => Classical.byContradiction fun hp => h (approximation C g l hA hH hg hc cov hp)
    rintro h ⟨_,hp,_⟩
    rw [h] at hp
    contradiction
  rw [he]
  obtain ⟨t,ht,hu⟩ := expected C g l
  exact ⟨remaining C g l,ht.summable.tendsto_atTop_zero,t,ht,hu⟩

#print axioms approximation
#print axioms successful_rounds
end Deck
end KiwiLean.R412.Routing
