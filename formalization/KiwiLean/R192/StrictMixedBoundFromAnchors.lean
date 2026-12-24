module

public import KiwiLean.R192.StrictAnchorCloudReplacement

@[expose] public section

/-!
# R192 §2: retain an unequal pair until the final two slots

The weak replacement handles every slot except a chosen pair.
The same orthogonal conjugation moves that pair to the first
chosen anchor. Its witnessed-cloud inequality is strict there,
and each erased slot contributes a positive scalar, so strictness
propagates back to the original roster. This conclusion is
conditional on the concrete normalized anchor law and its
positive-probability geometric witness.
-/

namespace KiwiLean.R192.StrictMixedBoundFromAnchors

open MeasureTheory Matrix Set
open R192.ResolventMonotonicity R192.PositiveAnchorChange R192.MixedBoundFromAnchors
open R192.MatrixBernoulliReweight R192.CountableCloudReplacement
open R192.StrictCountableReplacement R192.AnchorCloudReplacement R192.StrictAnchorCloudReplacement
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

noncomputable section
variable {n : ℕ}

private theorem singleton_response (k l : Fin n) (r : Fin n → ℝ) (W X : Mat n) :
    response k {l} r W X = response k {l} (fun _ => r l) W X := by
  unfold response
  congr 1
  funext j
  by_cases h : j = l
  · subst j
    simp [testSlots]
  · simp [testSlots, h]

theorem splitProbability_pos (α : ℝ) {a : ℝ} (ha : 0 < a) : 0 < splitProbability α a :=
  inv_pos.mpr (add_pos zero_lt_one (Real.rpow_pos_of_pos ha _))

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S T : Ω → Mat n}

/-- The strict two-slot inequality at one anchor is moved back to
the original roster. The single remaining slot uses the checked
non-strict one-slot estimate. -/
theorem strict_two_roster [IsProbabilityMeasure μ] {α : ℝ}
    (weak : AnchorReplacement α S T μ)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (r : Fin n → ℝ) {k l : Fin n} (kl : k ≠ l) (pk : 0 < r k) (pl : 0 < r l)
    (strict : splitProbability α (r k) *
      (∫ ω, response k {l} (fun _ => r l / r k) 1 (anchorMatrix (S ω) (T ω) (r k)) ∂μ) <
      ∫ ω, response k {l} (fun _ => r l / r k) (anchorMatrix (S ω) (T ω) (r k))
        (anchorMatrix (S ω) (T ω) (r k)) ∂μ) :
    (∏ j ∈ insert k ({l} : Finset (Fin n)), splitProbability α (r j)) <
      ∫ ω, rosterMixed (S ω) (T ω) (insert k {l}) r ∂μ := by
  let pair := insert k ({l} : Finset (Fin n))
  let B ω := anchorMatrix (S ω) (T ω) (r k)
  let q j := r j / r k
  have kIn : k ∈ pair := Finset.mem_insert_self _ _
  have kNotIn : k ∉ ({l} : Finset (Fin n)) := by simpa using kl
  have positive (j : Fin n) (hj : j ∈ pair) : 0 < r j := by
    rcases Finset.mem_insert.mp hj with h | h
    · simpa only [h] using pk
    · simpa only [Finset.mem_singleton.mp h] using pl
  have erased : pair.erase k = {l} := Finset.erase_insert kNotIn
  have originalPair : (∫ ω, rosterMixed (S ω) (T ω) pair r ∂μ) =
      ∫ ω, response k {l} (fun _ => r l / r k) (B ω) (B ω) ∂μ := by
    apply integral_congr_ae
    exact (hS.and hT).mono (fun ω h => by
      have eq := (move_roster_to_anchor (S ω) (T ω) h.1 h.2 kIn positive).1
      change rosterMixed (S ω) (T ω) pair r = response k (pair.erase k) q (B ω) (B ω) at eq
      rw [erased, singleton_response k l q] at eq
      exact eq)
  have originalSingle : (∫ ω, rosterMixed (S ω) (T ω) {l} r ∂μ) =
      ∫ ω, response k {l} (fun _ => r l / r k) 1 (B ω) ∂μ := by
    apply integral_congr_ae
    exact (hS.and hT).mono (fun ω h => by
      have eq := (move_roster_to_anchor (S ω) (T ω) h.1 h.2 kIn positive).2
      change rosterMixed (S ω) (T ω) (pair.erase k) r = response k (pair.erase k) q 1 (B ω) at eq
      rw [erased, singleton_response k l q] at eq
      exact eq)
  have ordinarySingle : splitProbability α (r l) ≤
      ∫ ω, rosterMixed (S ω) (T ω) {l} r ∂μ := by
    simpa only [Finset.prod_singleton] using expected_roster_lower_bound weak hS hT {l} r
      (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact pl)
  rw [Finset.prod_insert kNotIn, Finset.prod_singleton]
  exact (mul_le_mul_of_nonneg_left ordinarySingle (splitProbability_nonneg α pk)).trans_lt
    (by simpa only [originalSingle, originalPair, pair, B] using strict)

/-- Add back arbitrarily many erased slots without losing a
strict inequality already proved on a subroster. -/
theorem strict_roster_of_subroster {α : ℝ}
    (weak : AnchorReplacement α S T μ)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {r : Fin n → ℝ} {base active : Finset (Fin n)} (subset : base ⊆ active)
    (positive : ∀ j ∈ active, 0 < r j)
    (strictBase : (∏ j ∈ base, splitProbability α (r j)) <
      ∫ ω, rosterMixed (S ω) (T ω) base r ∂μ) :
    (∏ j ∈ active, splitProbability α (r j)) <
      ∫ ω, rosterMixed (S ω) (T ω) active r ∂μ := by
  revert subset positive
  induction active using Finset.strongInductionOn with
  | _ A ih =>
    intro subset positive
    by_cases eq : A = base
    · subst A
      exact strictBase
    · have proper : base ⊂ A := lt_of_le_of_ne subset (Ne.symm eq)
      obtain ⟨j, hj, smaller⟩ := Finset.ssubset_iff_exists_subset_erase.mp proper
      have strictErase := ih (A.erase j) (Finset.erase_ssubset hj) smaller
        (fun x hx => positive x (Finset.mem_of_mem_erase hx))
      have weakAdd := erase_one_expected weak hS hT hj positive
      rw [← Finset.mul_prod_erase A (fun x => splitProbability α (r x)) hj]
      exact (mul_lt_mul_of_pos_left strictErase (splitProbability_pos α (positive j hj))).trans_le
        weakAdd

/-- Strict Eq. (3) on the original active roster, once the
chosen anchor's actual law has a positive-probability pair. -/
theorem strict_expected_roster_of_cloud {Ξ ι : Type*} [MeasurableSpace Ξ] [Countable ι]
    [IsProbabilityMeasure μ] (e : ℕ ≃ ι) {α : ℝ} (weak : AnchorReplacement α S T μ)
    (mS : Measurable S) (mT : Measurable T)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {active : Finset (Fin n)} {r : Fin n → ℝ} (positive : ∀ j ∈ active, 0 < r j)
    {k l : Fin n} (hk : k ∈ active) (hl : l ∈ active) (differentRadii : r k ≠ r l)
    (W : AnchorCloudWitness (Ξ := Ξ) (ι := ι) α S T μ (r k))
    (pairEvent : 0 < W.uncoloredLaw {ω | HasWitness (W.atoms ω)}) :
    (∏ j ∈ active, splitProbability α (r j)) <
      ∫ ω, rosterMixed (S ω) (T ω) active r ∂μ := by
  have differentSlots : k ≠ l := fun h => differentRadii (congrArg r h)
  have ratioPos : 0 < r l / r k := div_pos (positive l hl) (positive k hk)
  have ratioNe : r l / r k ≠ 1 := by
    intro h
    apply differentRadii
    simpa only [one_mul, eq_comm] using (div_eq_iff (positive k hk).ne').mp h
  have strict := strict_at_anchor_of_cloud e mS mT (positive k hk) W pairEvent
    differentSlots ratioPos ratioNe
  have base := strict_two_roster weak hS hT r differentSlots (positive k hk) (positive l hl) strict
  have inc : insert k ({l} : Finset (Fin n)) ⊆ active := by
    intro j hj
    rcases Finset.mem_insert.mp hj with he | he
    · simpa only [he] using hk
    · simpa only [Finset.mem_singleton.mp he] using hl
  exact strict_roster_of_subroster weak hS hT inc positive base

end Random
end
end KiwiLean.R192.StrictMixedBoundFromAnchors
