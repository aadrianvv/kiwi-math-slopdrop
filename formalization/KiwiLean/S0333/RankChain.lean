import KiwiLean.S0333.FinPath
import KiwiLean.S0333.Rank

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators

noncomputable section

abbrev RankState (K : ℕ) := Fin (K + 1)

def rankZero (K : ℕ) : RankState K := ⟨0, by omega⟩

def rankTop (K : ℕ) : RankState K := ⟨K, by omega⟩

def rankDown {K : ℕ} (k : RankState K) (hk : 0 < k.val) : RankState K :=
  ⟨k.val - 1, by have := k.isLt; omega⟩

def rankUp {K : ℕ} (k : RankState K) (hk : k.val < K) : RankState K :=
  ⟨k.val + 1, by have := k.isLt; omega⟩

@[simp] lemma rankZero_val (K : ℕ) : (rankZero K).val = 0 := rfl

@[simp] lemma rankTop_val (K : ℕ) : (rankTop K).val = K := rfl

@[simp] lemma rankDown_val {K : ℕ} (k : RankState K) (hk : 0 < k.val) :
    (rankDown k hk).val = k.val - 1 := rfl

@[simp] lemma rankUp_val {K : ℕ} (k : RankState K) (hk : k.val < K) :
    (rankUp k hk).val = k.val + 1 := rfl

def rankStep {K : ℕ} (p : ℝ) (k l : RankState K) : ℝ :=
  if h0 : k.val = 0 then
    if l = rankZero K then 1 else 0
  else if hK : k.val = K then
    (if l = rankDown k (Nat.pos_of_ne_zero h0) then p else 0) +
      if l = k then 1 - p else 0
  else
    let hkpos : 0 < k.val := Nat.pos_of_ne_zero h0
    let hkK : k.val < K := by have := k.isLt; omega
    (if l = rankDown k hkpos then p else 0) +
      if l = rankUp k hkK then 1 - p else 0

lemma sum_ite_mul {K : ℕ} (a : RankState K) (c : ℝ) (f : RankState K → ℝ) :
    ∑ l, (if l = a then c else 0) * f l = c * f a := by
  classical
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro b _ hb
    simp [hb]
  · intro h
    simp at h
  · simp

lemma rankStep_nonneg {K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k l : RankState K) : 0 ≤ rankStep p k l := by
  unfold rankStep
  split <;> split <;> positivity

lemma rankStep_weighted_zero {K : ℕ} (p : ℝ) (f : RankState K → ℝ) :
    ∑ l, rankStep p (rankZero K) l * f l = f (rankZero K) := by
  simp only [rankStep, dite_eq_left (show (rankZero K).val = 0 from rfl)]
  rw [sum_ite_mul, one_mul]

lemma rankStep_weighted_top {K : ℕ} (hK : 0 < (rankTop K).val) (p : ℝ)
    (f : RankState K → ℝ) :
    ∑ l, rankStep p (rankTop K) l * f l =
      p * f (rankDown (rankTop K) hK) + (1 - p) * f (rankTop K) := by
  have h0 : (rankTop K).val ≠ 0 := by omega
  have htop : (rankTop K).val = K := by simp
  simp only [rankStep, dite_eq_right h0, dite_eq_left htop]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_ite_mul, sum_ite_mul]

lemma rankStep_weighted_interior {K : ℕ} (k : RankState K)
    (h0 : k.val ≠ 0) (hK : k.val ≠ K) (p : ℝ) (f : RankState K → ℝ) :
    ∑ l, rankStep p k l * f l =
      p * f (rankDown k (Nat.pos_of_ne_zero h0)) +
        (1 - p) * f (rankUp k (by have := k.isLt; omega)) := by
  simp only [rankStep, dite_eq_right h0, dite_eq_right hK]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_ite_mul, sum_ite_mul]

lemma rankStep_total {K : ℕ} (p : ℝ) (k : RankState K) :
    ∑ l, rankStep p k l = 1 := by
  by_cases h0 : k.val = 0
  · have hk : k = rankZero K := by apply Fin.ext; simpa using h0
    subst k
    simpa using rankStep_weighted_zero (K := K) p (fun _ => 1)
  · by_cases hK : k.val = K
    · have hk : k = rankTop K := by apply Fin.ext; simpa using hK
      subst k
      by_cases hpos : 0 < K
      · have htop : 0 < (rankTop K).val := by simpa using hpos
        simpa using rankStep_weighted_top (K := K) htop p (fun _ => 1)
      · have : K = 0 := by omega
        subst K
        exact (h0 rfl).elim
    · simpa using rankStep_weighted_interior k h0 hK p (fun _ => 1)

end

end KiwiLean.S0333
