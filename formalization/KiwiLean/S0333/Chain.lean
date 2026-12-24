import KiwiLean.S0333.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SimpRw

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators

noncomputable section

abbrev Word (K : ℕ) := Σ k : Fin K, Fin k.1 → Bool

abbrev State (T K : ℕ) := Option (Σ _ : Fin T, Word K)

namespace Word

variable {K : ℕ}

def empty (K : ℕ) [NeZero K] : Word K :=
  ⟨⟨0, NeZero.pos K⟩, fun i => Fin.elim0 i⟩

def length (w : Word K) : ℕ := w.1.1

lemma length_lt (w : Word K) : w.length < K := w.1.2

def append (w : Word K) (b : Bool) (h : w.length + 1 < K) : Word K :=
  ⟨⟨w.length + 1, h⟩, Fin.snoc w.2 b⟩

def append? (w : Word K) (b : Bool) : Option (Word K) :=
  if h : w.length + 1 < K then some (w.append b h) else none

def erase (w : Word K) [NeZero K] : Word K :=
  if h : w.length = 0 then empty K
  else
    ⟨⟨w.length - 1, by have := Word.length_lt w; omega⟩,
      fun i => w.2 (Fin.castLE (Nat.sub_le _ _) i)⟩

@[simp] lemma length_empty (K : ℕ) [NeZero K] : (empty K).length = 0 := rfl

@[simp] lemma length_append (w : Word K) (b : Bool) (h : w.length + 1 < K) :
    (w.append b h).length = w.length + 1 := rfl

@[simp] lemma erase_empty (K : ℕ) [NeZero K] : (empty K).erase = empty K := by
  simp [erase]

lemma length_erase (w : Word K) [NeZero K] :
    w.erase.length = if w.length = 0 then 0 else w.length - 1 := by
  by_cases h : w.length = 0
  · simp [erase, h]
  · simp [erase, h]
    rfl

lemma append?_eq_some_iff {w w' : Word K} {b : Bool} :
    w.append? b = some w' ↔ ∃ h : w.length + 1 < K, w' = w.append b h := by
  by_cases h : w.length + 1 < K
  · simp [append?, h, eq_comm]
  · simp [append?, h]

end Word

def countdownPred {T : ℕ} (t : Fin T) (h : 0 < t.1) : Fin T :=
  ⟨t.1 - 1, by have := t.2; omega⟩

@[simp] lemma countdownPred_val {T : ℕ} (t : Fin T) (h : 0 < t.1) :
    (countdownPred t h).1 = t.1 - 1 := rfl

def stateLabel {T K : ℕ} (s : State T K) : ℕ :=
  match s with
  | none => 0
  | some ⟨t, _⟩ => t.1 + 1

noncomputable def stepMass {T K : ℕ} [NeZero K] (p : ℝ) (s s' : State T K) : ℝ := by
  classical
  cases s with
  | none => exact if s' = none then 1 else 0
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · exact if s' = none then 1 else 0
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        by_cases hleaf : w.length + 1 = K
        · exact (if s' = none then p else 0) +
            if s' = some ⟨countdownPred t htpos, w.erase⟩ then 1 - p else 0
        · have happend : w.length + 1 < K := by have := w.length_lt; omega
          exact (if s' = some ⟨countdownPred t htpos, w.append false happend⟩ then p / 2 else 0) +
            (if s' = some ⟨countdownPred t htpos, w.append true happend⟩ then p / 2 else 0) +
            if s' = some ⟨countdownPred t htpos, w.erase⟩ then 1 - p else 0

lemma stepMass_nonneg {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s s' : State T K) : 0 ≤ stepMass p s s' := by
  classical
  cases s with
  | none =>
      simp [stepMass]
      split <;> norm_num
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · simp [stepMass, ht]
        split <;> norm_num
      · by_cases hleaf : w.length + 1 = K
        · simp [stepMass, ht, hleaf]
          positivity
        · simp [stepMass, ht, hleaf]
          positivity

lemma stepMass_total {T K : ℕ} [NeZero K] (p : ℝ) (s : State T K) :
    ∑ s', stepMass p s s' = 1 := by
  classical
  cases s with
  | none => rw [Fintype.sum_option]; simp [stepMass]
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · rw [Fintype.sum_option]
        simp [stepMass, ht]
      · by_cases hleaf : w.length + 1 = K
        · rw [Fintype.sum_option]
          simp [stepMass, ht, hleaf]
        · rw [Fintype.sum_option]
          simp [stepMass, ht, hleaf]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring

noncomputable def stepPMF {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : State T K) : PMF (State T K) :=
  PMF.ofFintype (fun s' => ENNReal.ofReal (stepMass p s s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => stepMass_nonneg hp0 hp1 s i),
      stepMass_total, ENNReal.ofReal_one])

lemma stepPMF_apply_toReal {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s s' : State T K) :
    (stepPMF hp0 hp1 s s').toReal = stepMass p s s' := by
  change (ENNReal.ofReal (stepMass p s s')).toReal = stepMass p s s'
  exact ENNReal.toReal_ofReal (stepMass_nonneg hp0 hp1 s s')

noncomputable def stepKernel {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State T K → PMF (State T K) :=
  stepPMF hp0 hp1

lemma stateLabel_lt_of_stepMass_pos {T K : ℕ} [NeZero K] {p : ℝ}
    {s s' : State T K} (h : 0 < stepMass p s s') (hs : s ≠ none) :
    stateLabel s' < stateLabel s := by
  classical
  cases s with
  | none => exact (hs rfl).elim
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · by_cases h0 : s' = none
        · subst s'
          simp [stateLabel, ht]
        · simp [stepMass, ht, h0] at h
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        by_cases hleaf : w.length + 1 = K
        · by_cases h0 : s' = none
          · subst s'
            simp [stateLabel]
          · by_cases he : s' = some ⟨countdownPred t htpos, w.erase⟩
            · subst s'
              simp [stateLabel, countdownPred]
              omega
            · simp [stepMass, ht, hleaf, h0, he] at h
        · have happend : w.length + 1 < K := by have := w.length_lt; omega
          by_cases h0 : s' = some ⟨countdownPred t htpos, w.append false happend⟩
          · subst s'
            simp [stateLabel, countdownPred]
            omega
          · by_cases h1 : s' = some ⟨countdownPred t htpos, w.append true happend⟩
            · subst s'
              simp [stateLabel, countdownPred]
              omega
            · by_cases he : s' = some ⟨countdownPred t htpos, w.erase⟩
              · subst s'
                simp [stateLabel, countdownPred]
                omega
              · simp [stepMass, ht, hleaf, h0, h1, he] at h

lemma sum_range_two_pow (K : ℕ) : ∑ i ∈ Finset.range K, 2 ^ i = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h : 0 < 2 ^ K := pow_pos (by norm_num) _
      omega

lemma card_Word (K : ℕ) : Fintype.card (Word K) = 2 ^ K - 1 := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_range_two_pow K

lemma card_State (T K : ℕ) : Fintype.card (State T K) = 1 + T * (2 ^ K - 1) := by
  classical
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin, card_Word, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  exact Nat.add_comm _ _

end

end KiwiLean.S0333
