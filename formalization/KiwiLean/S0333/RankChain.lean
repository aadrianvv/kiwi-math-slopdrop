import KiwiLean.S0333.FinPath
import KiwiLean.S0333.Rank

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators

open FinPath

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

lemma rank_martingale_identity (p ρ : ℝ) (k : ℕ) (hq : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hk : 1 ≤ k) :
    p * ρ ^ (k - 1) + (1 - p) * ρ ^ (k + 1) = ρ ^ k := by
  have hpowk : ρ ^ k = ρ ^ (k - 1) * ρ := by
    calc
      ρ ^ k = ρ ^ ((k - 1) + 1) := by congr 1; omega
      _ = ρ ^ (k - 1) * ρ := pow_succ ρ (k - 1)
  have hpowsucc : ρ ^ (k + 1) = ρ ^ (k - 1) * ρ ^ 2 := by
    calc
      ρ ^ (k + 1) = ρ ^ ((k - 1) + 2) := by congr 1; omega
      _ = ρ ^ (k - 1) * ρ ^ 2 := pow_add ρ (k - 1) 2
  rw [hpowk, hpowsucc, hρ]
  field_simp
  ring

lemma hitBeforeProb_rank_le_of_martingale {K : ℕ} (hK : 0 < K) (p ρ : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ 1 - p) (hρ : 0 ≤ ρ)
    (hmart : ∀ k : ℕ, 1 ≤ k →
      p * ρ ^ (k - 1) + (1 - p) * ρ ^ (k + 1) = ρ ^ k)
    (n : ℕ) (k : RankState K) :
    hitBeforeProb (rankStep p) (fun j => j = rankZero K) (fun j => j = rankTop K) k n ≤
      ρ ^ k.val := by
  have hne : rankZero K ≠ rankTop K := by
    intro h
    have hv := congrArg Fin.val h
    simp only [rankZero_val, rankTop_val] at hv
    omega
  induction n generalizing k with
  | zero =>
      rw [hitBeforeProb_zero]
      by_cases hzero : k = rankZero K
      · subst k
        simp [hne]
      · rw [ite_eq_right (by simp [hzero])]
        exact pow_nonneg hρ k.val
  | succ n ih =>
      rw [hitBeforeProb_succ (rankStep_total p)]
      by_cases hzero : k = rankZero K
      · subst k
        simp [hne]
      · by_cases htop : k = rankTop K
        · subst k
          simp [pow_nonneg hρ]
        · have h0 : k.val ≠ 0 := by
            intro h
            apply hzero
            apply Fin.ext
            simpa using h
          have htopval : k.val ≠ K := by
            intro h
            apply htop
            apply Fin.ext
            simpa using h
          have hkpos : 0 < k.val := Nat.pos_of_ne_zero h0
          have hkK : k.val < K := by have := k.isLt; omega
          rw [ite_eq_right (by simp [hzero]),
            ite_eq_left (by simp [hzero, htop])]
          rw [rankStep_weighted_interior k h0 htopval]
          have ihdown := ih (rankDown k hkpos)
          have ihup := ih (rankUp k hkK)
          change hitBeforeProb (rankStep p) (fun j => j = rankZero K)
            (fun j => j = rankTop K) (rankDown k hkpos) n ≤ ρ ^ (k.val - 1) at ihdown
          change hitBeforeProb (rankStep p) (fun j => j = rankZero K)
            (fun j => j = rankTop K) (rankUp k hkK) n ≤ ρ ^ (k.val + 1) at ihup
          calc
            p * hitBeforeProb (rankStep p) (fun j => j = rankZero K)
                  (fun j => j = rankTop K) (rankDown k hkpos) n +
                (1 - p) * hitBeforeProb (rankStep p) (fun j => j = rankZero K)
                  (fun j => j = rankTop K) (rankUp k hkK) n
                ≤ p * ρ ^ (k.val - 1) + (1 - p) * ρ ^ (k.val + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left ihdown hp)
                (mul_le_mul_of_nonneg_left ihup hq)
            _ = ρ ^ k.val := hmart k.val hkpos

lemma hitBeforeProb_rank_le {K : ℕ} (hK : 0 < K) {p ρ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ 1 - p) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (n : ℕ) (k : RankState K) :
    hitBeforeProb (rankStep p) (fun j => j = rankZero K) (fun j => j = rankTop K) k n ≤
      ρ ^ k.val :=
  hitBeforeProb_rank_le_of_martingale hK p ρ hp hq hρ0
    (fun k hk => rank_martingale_identity p ρ k hqne hρ hk) n k

lemma hitProb_rank_le_hitBefore_add_top {K : ℕ} (hK : 0 < K) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (k : RankState K) :
    hitProb (rankStep p) (fun j => j = rankZero K) k n ≤
      hitBeforeProb (rankStep p) (fun j => j = rankZero K) (fun j => j = rankTop K) k n +
        hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n := by
  have hP0 : ∀ x y : RankState K, 0 ≤ rankStep p x y :=
    fun x y => rankStep_nonneg hp0 hp1 x y
  have hP1 : ∀ x : RankState K, ∑ y, rankStep p x y = 1 := rankStep_total p
  have hne : rankZero K ≠ rankTop K := by
    intro h
    have hv := congrArg Fin.val h
    simp only [rankZero_val, rankTop_val] at hv
    omega
  have hne' : rankTop K ≠ rankZero K := Ne.symm hne
  induction n generalizing k with
  | zero =>
      simp only [hitProb_zero, hitBeforeProb_zero]
      rw [ite_eq_right hne']
      simp only [add_zero]
      by_cases hzero : k = rankZero K
      · subst k
        simp [hne]
      · simp [hzero]
  | succ n ih =>
      rw [hitProb_succ hP1, hitBeforeProb_succ hP1]
      by_cases hzero : k = rankZero K
      · subst k
        have hnonneg : 0 ≤ hitProb (rankStep p) (fun j => j = rankZero K)
            (rankTop K) (n + 1) := hitProb_nonneg hP0 _ _ _
        simp [hne, hnonneg]
      · by_cases htop : k = rankTop K
        · subst k
          simp [hzero, hitProb_succ hP1]
        · simp [hzero, htop]
          calc
            ∑ y, rankStep p k y * hitProb (rankStep p) (fun j => j = rankZero K) y n
                ≤ ∑ y, rankStep p k y *
                  (hitBeforeProb (rankStep p) (fun j => j = rankZero K)
                      (fun j => j = rankTop K) y n +
                    hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n) := by
              apply Finset.sum_le_sum
              intro y _
              exact mul_le_mul_of_nonneg_left (ih y) (hP0 k y)
            _ = (∑ y, rankStep p k y * hitBeforeProb (rankStep p)
                  (fun j => j = rankZero K) (fun j => j = rankTop K) y n) +
                hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, rankStep_total p, one_mul]
            _ ≤ (∑ y, rankStep p k y * hitBeforeProb (rankStep p)
                  (fun j => j = rankZero K) (fun j => j = rankTop K) y n) +
                hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) (n + 1) :=
              add_le_add le_rfl (hitProb_step hP0 hP1 _ _ n)

lemma hitProb_rankTop_succ_le {K : ℕ} (hK : 0 < K) {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (n : ℕ) :
    hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) (n + 1) ≤
      p * ρ ^ (K - 1) + hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n := by
  have hq : 0 ≤ 1 - p := by linarith
  have hne : rankZero K ≠ rankTop K := by
    intro h
    have hv := congrArg Fin.val h
    simp only [rankZero_val, rankTop_val] at hv
    omega
  have hne' : rankTop K ≠ rankZero K := Ne.symm hne
  have htop : 0 < (rankTop K).val := by simpa using hK
  rw [hitProb_succ (rankStep_total p), ite_eq_right hne',
    rankStep_weighted_top htop]
  have hdecomp := hitProb_rank_le_hitBefore_add_top hK hp0 hp1 n (rankDown (rankTop K) htop)
  have hexc := hitBeforeProb_rank_le hK hp0 hq hqne hρ hρ0 n (rankDown (rankTop K) htop)
  change hitBeforeProb (rankStep p) (fun j => j = rankZero K)
    (fun j => j = rankTop K) (rankDown (rankTop K) htop) n ≤ ρ ^ (K - 1) at hexc
  have hcomb : hitProb (rankStep p) (fun j => j = rankZero K)
      (rankDown (rankTop K) htop) n ≤
      ρ ^ (K - 1) + hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n :=
    hdecomp.trans (add_le_add hexc le_rfl)
  calc
    p * hitProb (rankStep p) (fun j => j = rankZero K) (rankDown (rankTop K) htop) n +
        (1 - p) * hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n
        ≤ p * (ρ ^ (K - 1) +
          hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n) +
        (1 - p) * hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n :=
      add_le_add (mul_le_mul_of_nonneg_left hcomb hp0) le_rfl
    _ = p * ρ ^ (K - 1) +
        hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n := by ring

lemma hitProb_rankTop_le_mul {K : ℕ} (hK : 0 < K) {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (n : ℕ) :
    hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n ≤
      (n : ℝ) * (p * ρ ^ (K - 1)) := by
  have hne : rankZero K ≠ rankTop K := by
    intro h
    have hv := congrArg Fin.val h
    simp only [rankZero_val, rankTop_val] at hv
    omega
  have hne' : rankTop K ≠ rankZero K := Ne.symm hne
  induction n with
  | zero => simp [hitProb_zero, hne']
  | succ n ih =>
      calc
        hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) (n + 1)
            ≤ p * ρ ^ (K - 1) +
              hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n :=
          hitProb_rankTop_succ_le hK hp0 hp1 hqne hρ hρ0 n
        _ ≤ p * ρ ^ (K - 1) + (n : ℝ) * (p * ρ ^ (K - 1)) :=
          add_le_add le_rfl ih
        _ = ((n + 1 : ℕ) : ℝ) * (p * ρ ^ (K - 1)) := by push_cast; ring

lemma hitProb_rankTop_le_mul_power {K : ℕ} (hK : 0 < K) {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (n : ℕ) :
    hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n ≤
      (n : ℝ) * ρ ^ (K - 1) := by
  calc
    hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n
        ≤ (n : ℝ) * (p * ρ ^ (K - 1)) :=
      hitProb_rankTop_le_mul hK hp0 hp1 hqne hρ hρ0 n
    _ ≤ (n : ℝ) * ρ ^ (K - 1) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simpa using mul_le_mul_of_nonneg_right hp1 (pow_nonneg hρ0 (K - 1))

lemma expectedHitAge_rankTop_lower {K : ℕ} (hK : 0 < K) {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (n : ℕ)
    (hn : (n : ℝ) * ρ ^ (K - 1) ≤ 1 / 4) :
    3 * (n : ℝ) / 4 ≤ expectedHitAge (rankStep p) (fun j => j = rankZero K)
      (rankTop K) n := by
  have hP0 : ∀ x y : RankState K, 0 ≤ rankStep p x y :=
    fun x y => rankStep_nonneg hp0 hp1 x y
  have hhit : hitProb (rankStep p) (fun j => j = rankZero K) (rankTop K) n ≤ 1 / 4 :=
    (hitProb_rankTop_le_mul_power hK hp0 hp1 hqne hρ hρ0 n).trans hn
  exact expectedHitAge_lower_of_hitProb_le_quarter hP0 (rankStep_total p) _ _ _ hhit

end

end KiwiLean.S0333
