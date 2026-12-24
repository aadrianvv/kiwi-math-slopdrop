module

public import KiwiLean.R192.PositiveAnchorChange
public import KiwiLean.R192.CountableCloudReplacement
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

@[expose] public section

/-!
# R192 §2: non-strict Eq. (3) from the one-anchor inequalities

Use one common orthogonal matrix from Eq. (4) for every slot of
the mixed discriminant, including the identity slots. Translate
to the chosen anchor, apply its one-slot expectation inequality,
and translate back to the original S,T law. Erase one entry from
the active roster and repeat. This does not use or assert
independence of the colors for different anchors, and does not
assert strictness.
-/

namespace KiwiLean.R192.MixedBoundFromAnchors

open MeasureTheory Matrix Set
open R192.ResolventMonotonicity R192.PositiveAnchorChange
open R192.MixedDiscriminantNormalized R192.MixedDiscriminantIntegral R192.MixedBernoulliStep
open R192.MatrixBernoulliReweight R192.CountableCloudReplacement
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

noncomputable section
variable {n : ℕ}

/-- The manuscript's first-color probability in real arithmetic. -/
def splitProbability (α a : ℝ) : ℝ := (1 + a ^ α)⁻¹

theorem splitProbability_nonneg (α : ℝ) {a : ℝ} (ha : 0 < a) :
    0 ≤ splitProbability α a :=
  inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg ha.le _))

/-- Put a reweighted copy of the common matrix in each active
slot and the identity in all other slots. -/
def rosterSlots (active : Finset (Fin n)) (r : Fin n → ℝ) (B : Mat n) (j : Fin n) : Mat n :=
  if j ∈ active then reweight (r j) B else 1

/-- Read every occupied slot at the original common anchor B=B₁. -/
def rosterMixed (S T : Mat n) (active : Finset (Fin n)) (r : Fin n → ℝ) : ℝ :=
  mixed (rosterSlots active r (anchorMatrix S T 1))

@[simp] theorem rosterMixed_empty (S T : Mat n) (r : Fin n → ℝ) : rosterMixed S T ∅ r = 1 := by
  unfold rosterMixed
  have e : rosterSlots ∅ r (anchorMatrix S T 1) = fun _ => 1 := by
    funext j
    simp [rosterSlots]
  rw [e, mixed_const, Matrix.det_one]

theorem rosterMixed_univ (S T : Mat n) (r : Fin n → ℝ) :
    rosterMixed S T Finset.univ r = mixed (fun j => reweight (r j) (anchorMatrix S T 1)) := by
  unfold rosterMixed
  congr 1
  funext j
  simp [rosterSlots]

private theorem slots_insert_mark {active : Finset (Fin n)} {r : Fin n → ℝ} {k : Fin n}
    (hk : k ∈ active) (B : Mat n) :
    rosterSlots active r B = testSlots k (reweight (r k) B) (active.erase k) r B := by
  funext j
  by_cases h : j = k
  · subst j
    simp [rosterSlots, testSlots, hk]
  · simp [rosterSlots, testSlots, h, Finset.mem_erase]

private theorem slots_erase_mark (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (B : Mat n) :
    rosterSlots (active.erase k) r B = testSlots k 1 (active.erase k) r B := by
  funext j
  by_cases h : j = k
  · subst j
    simp [rosterSlots, testSlots]
  · simp [rosterSlots, testSlots, h]

/-- The two rosters, before and after erasing one slot, are both
transported by the same orthogonal matrix. -/
theorem move_roster_to_anchor (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef)
    {active : Finset (Fin n)} {r : Fin n → ℝ} {k : Fin n} (hk : k ∈ active)
    (positive : ∀ j ∈ active, 0 < r j) :
    let a := r k
    let B := anchorMatrix S T a
    let shifted := fun j => r j / a
    rosterMixed S T active r = response k (active.erase k) shifted B B ∧
      rosterMixed S T (active.erase k) r = response k (active.erase k) shifted 1 B := by
  dsimp only
  let B₁ := anchorMatrix S T 1
  let B := anchorMatrix S T (r k)
  let rest := active.erase k
  let q := fun j => r j / r k
  obtain ⟨O, orthogonal, anchorSlot, otherSlots⟩ := actual_anchor_all (positive k hk) S T hS hT
  have Itrans : O * (1 : Mat n) * Oᵀ = 1 := by simpa only [mul_one] using orthogonal
  have sameBasis (W W' : Mat n) (mark : W' = O * W * Oᵀ) :
      response k rest q W' B = response k rest r W B₁ := by
    have slotsEq : testSlots k W' rest q B =
        fun j => O * testSlots k W rest r B₁ j * Oᵀ := by
      funext j
      by_cases hj : j = k
      · simpa only [testSlots, ite_eq_left hj] using mark
      · by_cases hm : j ∈ rest
        · simp only [testSlots, ite_eq_right hj, ite_eq_left hm]
          exact otherSlots (r j) (positive j (Finset.mem_of_mem_erase hm))
        · simpa only [testSlots, ite_eq_right hj, ite_eq_right hm] using Itrans.symm
    simp only [response, slotsEq, mixed_common_conjugation _ O Oᵀ orthogonal]
  constructor
  · calc
      rosterMixed S T active r = response k rest r (reweight (r k) B₁) B₁ := by
        simp only [rosterMixed, response, slots_insert_mark hk, B₁, rest]
      _ = response k rest q B B := (sameBasis _ _ anchorSlot.symm).symm
  · calc
      rosterMixed S T (active.erase k) r = response k rest r 1 B₁ := by
        simp only [rosterMixed, response, slots_erase_mark k active r, B₁, rest]
      _ = response k rest q 1 B := (sameBasis _ _ Itrans.symm).symm

theorem measurable_anchor {Ω : Type*} [MeasurableSpace Ω]
    {S T : Ω → Mat n} (mS : Measurable S) (mT : Measurable T) (a : ℝ) :
    Measurable (fun ω => anchorMatrix (S ω) (T ω) a) := by
  let P := fun ω => CFC.sqrt (S ω + a • T ω)
  have mp : Measurable P := CFC.measurable_sqrt.comp (mS.add (mT.const_smul a))
  have mi : Measurable (fun X : Mat n => X⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact ((mi.comp mp).mul mS).mul (mi.comp mp)

theorem measurable_rosterMixed {Ω : Type*} [MeasurableSpace Ω] {S T : Ω → Mat n}
    (mS : Measurable S) (mT : Measurable T) (active : Finset (Fin n)) (r : Fin n → ℝ) :
    Measurable (fun ω => rosterMixed (S ω) (T ω) active r) := by
  have slots : Measurable (fun ω => rosterSlots active r (anchorMatrix (S ω) (T ω) 1)) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ active
    · simpa only [rosterSlots, ite_eq_left hj, Function.comp_def] using
        (measurable_reweight_fixed (n := n) (r j)).comp (measurable_anchor mS mT 1)
    · simp only [rosterSlots, ite_eq_right hj]
      exact measurable_const
  exact (mixedContinuous n).cont.measurable.comp slots

theorem rosterMixed_mem_unit {S T : Mat n} (hS : S.PosDef) (hT : T.PosDef)
    {active : Finset (Fin n)} {r : Fin n → ℝ} (positive : ∀ j ∈ active, 0 < r j) :
    rosterMixed S T active r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hB0,hB1⟩ := anchor_mem_interval S T hS hT zero_lt_one
  have identity : (1 : Mat n).PosSemidef := (Matrix.PosDef.one : (1 : Mat n).PosDef).posSemidef
  let F := rosterSlots active r (anchorMatrix S T 1)
  have slots (j : Fin n) : F j ∈ Icc (0 : Mat n) 1 := by
    by_cases hj : j ∈ active
    · simpa only [F, rosterSlots, ite_eq_left hj, mem_Icc] using
        reweight_mem_interval (positive j hj) hB0 hB1
    · simpa only [F, rosterSlots, ite_eq_right hj, mem_Icc] using
        And.intro identity.nonneg (le_refl (1 : Mat n))
  refine ⟨mixed_nonneg F (fun j => (slots j).1.posSemidef), ?_⟩
  have upper := mixed_monotone_slots F (fun _ => 1)
    (fun j => (slots j).1.posSemidef) (fun _ => identity)
    (fun j => Matrix.le_iff.mp (slots j).2)
  simpa only [rosterMixed, F, mixed_const, Matrix.det_one] using upper

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S T : Ω → Mat n}

theorem integrable_rosterMixed [IsFiniteMeasure μ] (mS : Measurable S) (mT : Measurable T)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {active : Finset (Fin n)} {r : Fin n → ℝ} (positive : ∀ j ∈ active, 0 < r j) :
    Integrable (fun ω => rosterMixed (S ω) (T ω) active r) μ :=
  Integrable.of_mem_Icc 0 1 (measurable_rosterMixed mS mT active r).aemeasurable
    ((hS.and hT).mono (fun _ω h => rosterMixed_mem_unit h.1 h.2 positive))

/-- Each one-anchor replacement must hold under the same law μ
of S,T. There is no condition linking distinct colorings. -/
def AnchorReplacement (α : ℝ) (S T : Ω → Mat n) (μ : Measure Ω) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (k : Fin n) (active : Finset (Fin n)) (q : Fin n → ℝ),
    (∀ j ∈ active, 0 < q j) →
    splitProbability α a *
      (∫ ω, response k active q 1 (anchorMatrix (S ω) (T ω) a) ∂μ) ≤
      ∫ ω, response k active q (anchorMatrix (S ω) (T ω) a) (anchorMatrix (S ω) (T ω) a) ∂μ

theorem erase_one_expected {α : ℝ} (step : AnchorReplacement α S T μ)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {active : Finset (Fin n)} {r : Fin n → ℝ} {k : Fin n} (hk : k ∈ active)
    (positive : ∀ j ∈ active, 0 < r j) :
    splitProbability α (r k) * (∫ ω, rosterMixed (S ω) (T ω) (active.erase k) r ∂μ) ≤
      ∫ ω, rosterMixed (S ω) (T ω) active r ∂μ := by
  let B ω := anchorMatrix (S ω) (T ω) (r k)
  let q j := r j / r k
  let rest := active.erase k
  have qpos (j : Fin n) (hj : j ∈ rest) : 0 < q j :=
    div_pos (positive j (Finset.mem_of_mem_erase hj)) (positive k hk)
  have hstep := step (r k) (positive k hk) k rest q qpos
  have eraseEq : (∫ ω, rosterMixed (S ω) (T ω) rest r ∂μ) =
      ∫ ω, response k rest q 1 (B ω) ∂μ :=
    integral_congr_ae ((hS.and hT).mono (fun ω h => (move_roster_to_anchor (S ω) (T ω)
      h.1 h.2 hk positive).2))
  have fullEq : (∫ ω, rosterMixed (S ω) (T ω) active r ∂μ) =
      ∫ ω, response k rest q (B ω) (B ω) ∂μ :=
    integral_congr_ae ((hS.and hT).mono (fun ω h => (move_roster_to_anchor (S ω) (T ω)
      h.1 h.2 hk positive).1))
  rw [eraseEq, fullEq]
  exact hstep

/-- Eq. (3), with any occupied roster: multiply the individual
probabilities while erasing the slots one by one on μ. -/
theorem expected_roster_lower_bound [IsProbabilityMeasure μ] {α : ℝ}
    (step : AnchorReplacement α S T μ)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (active : Finset (Fin n)) (r : Fin n → ℝ) (positive : ∀ j ∈ active, 0 < r j) :
    (∏ j ∈ active, splitProbability α (r j)) ≤
      ∫ ω, rosterMixed (S ω) (T ω) active r ∂μ := by
  revert positive
  induction active using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert k rest hk ih =>
    intro positive
    have kmem : k ∈ insert k rest := Finset.mem_insert_self _ _
    have hprevious := ih (fun j hj => positive j (Finset.mem_insert_of_mem hj))
    have hnext := erase_one_expected step hS hT kmem positive
    rw [Finset.erase_insert hk] at hnext
    rw [Finset.prod_insert hk]
    exact (mul_le_mul_of_nonneg_left hprevious (splitProbability_nonneg α (positive k kmem))).trans hnext

/-- The full-slot case consumed by the opposite-moment proof. -/
theorem expected_full_lower_bound [IsProbabilityMeasure μ] {α : ℝ}
    (step : AnchorReplacement α S T μ)
    (hS : ∀ᵐ ω ∂μ, (S ω).PosDef) (hT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (r : Fin n → ℝ) (positive : ∀ j, 0 < r j) :
    (∏ j : Fin n, (1 + (r j) ^ α)⁻¹) ≤
      ∫ ω, mixed (fun j => reweight (r j) (anchorMatrix (S ω) (T ω) 1)) ∂μ := by
  simpa only [splitProbability, rosterMixed_univ] using
    expected_roster_lower_bound step hS hT Finset.univ r (fun j _ => positive j)

end Random
end
end KiwiLean.R192.MixedBoundFromAnchors
