import KiwiLean.S0333.RankChain
import KiwiLean.S0333.Chain

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators

open FinPath

noncomputable section

def stateRank {T K : ℕ} [NeZero K] : State T K → RankState K
  | none => rankZero K
  | some x => ⟨K - x.2.length, by have := x.2.length_lt; omega⟩

@[simp] lemma stateRank_none {T K : ℕ} [NeZero K] :
    stateRank (none : State T K) = rankZero K := by rfl

lemma stateRank_eq_zero_iff {T K : ℕ} [NeZero K] (s : State T K) :
    stateRank s = rankZero K ↔ s = none := by
  constructor
  · intro h
    cases s with
    | none => rfl
    | some x =>
        have hv := congrArg Fin.val h
        change K - x.2.length = 0 at hv
        have := x.2.length_lt
        omega
  · rintro rfl
    rfl

lemma stateRank_some_ne_zero {T K : ℕ} [NeZero K] (x : Σ _ : Fin T, Word K) :
    stateRank (some x) ≠ rankZero K := by
  intro h
  exact Option.some_ne_none x ((stateRank_eq_zero_iff (some x)).mp h)

lemma stateRank_empty {T K : ℕ} [NeZero K] (t : Fin T) :
    stateRank (some ⟨t, Word.empty K⟩) = rankTop K := by
  apply Fin.ext
  simp [stateRank, rankTop]

lemma stateRank_append_val {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K)
    (b : Bool) (h : w.length + 1 < K) :
    (stateRank (some ⟨t, w.append b h⟩)).val =
      (stateRank (some ⟨t, w⟩)).val - 1 := by
  simp only [stateRank, Word.length_append]
  have := w.length_lt
  omega

lemma stateRank_erase_val {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K) :
    (stateRank (some ⟨t, w.erase⟩)).val =
      if w.length = 0 then (stateRank (some ⟨t, w⟩)).val
      else (stateRank (some ⟨t, w⟩)).val + 1 := by
  by_cases hw : w.length = 0
  · simp [hw, stateRank, Word.length_erase]
  · rw [ite_eq_right hw]
    simp only [stateRank, Word.length_erase, ite_eq_right hw]
    have := w.length_lt
    omega

lemma sum_ite_mul_sigma {T K : ℕ} (a : Σ _ : Fin T, Word K) (c : ℝ)
    (f : (Σ _ : Fin T, Word K) → ℝ) :
    ∑ x, (if x = a then c else 0) * f x = c * f a := by
  classical
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro b _ hb
    simp [hb]
  · intro h
    simp at h
  · simp

lemma sum_stepMass_leaf {T K : ℕ} [NeZero K] (p : ℝ) (t : Fin T) (w : Word K)
    (ht : t.val ≠ 0) (hleaf : w.length + 1 = K) (f : RankState K → ℝ) :
    ∑ s', stepMass p (some ⟨t, w⟩) s' * f (stateRank s') =
      p * f (rankZero K) + (1 - p) *
        f (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w.erase⟩)) := by
  classical
  rw [Fintype.sum_option]
  simp [stepMass, ht, hleaf]

lemma sum_stepMass_ordinary {T K : ℕ} [NeZero K] (p : ℝ) (t : Fin T) (w : Word K)
    (ht : t.val ≠ 0) (hleaf : w.length + 1 ≠ K) (f : RankState K → ℝ) :
    ∑ s', stepMass p (some ⟨t, w⟩) s' * f (stateRank s') =
      (p / 2) * f (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht),
        w.append false (by have := w.length_lt; omega)⟩)) +
      (p / 2) * f (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht),
        w.append true (by have := w.length_lt; omega)⟩)) +
      (1 - p) * f (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w.erase⟩)) := by
  classical
  rw [Fintype.sum_option]
  simp [stepMass, ht, hleaf]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_ite_mul_sigma, sum_ite_mul_sigma, sum_ite_mul_sigma]

lemma stateRank_eq_top_of_length_eq_zero {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K)
    (hw : w.length = 0) : stateRank (some ⟨t, w⟩) = rankTop K := by
  apply Fin.ext
  change K - w.length = K
  rw [hw]
  rfl

lemma stateRank_leaf_val {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K)
    (hleaf : w.length + 1 = K) : (stateRank (some ⟨t, w⟩)).val = 1 := by
  change K - w.length = 1
  omega

lemma stateRank_append_eq_rankDown {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K)
    (b : Bool) (h : w.length + 1 < K) (hpos : 0 < (stateRank (some ⟨t, w⟩)).val) :
    stateRank (some ⟨t, w.append b h⟩) = rankDown (stateRank (some ⟨t, w⟩)) hpos := by
  apply Fin.ext
  exact stateRank_append_val t w b h

lemma stateRank_erase_eq_rankUp {T K : ℕ} [NeZero K] (t : Fin T) (w : Word K)
    (hw : w.length ≠ 0) (hK : (stateRank (some ⟨t, w⟩)).val < K) :
    stateRank (some ⟨t, w.erase⟩) = rankUp (stateRank (some ⟨t, w⟩)) hK := by
  apply Fin.ext
  rw [stateRank_erase_val, ite_eq_right hw]
  rfl

lemma stateRank_erase_eq_self_of_length_eq_zero {T K : ℕ} [NeZero K]
    (t : Fin T) (w : Word K) (hw : w.length = 0) :
    stateRank (some ⟨t, w.erase⟩) = stateRank (some ⟨t, w⟩) := by
  apply Fin.ext
  rw [stateRank_erase_val, ite_eq_left hw]

lemma stateRank_countdownPred {T K : ℕ} [NeZero K] (t : Fin T) (ht : 0 < t.val)
    (w : Word K) :
    stateRank (some ⟨countdownPred t ht, w⟩) = stateRank (some ⟨t, w⟩) := by
  apply Fin.ext
  rfl

lemma sum_stepMass_stateRank {T K : ℕ} [NeZero K] (p : ℝ) (t : Fin T) (w : Word K)
    (ht : t.val ≠ 0) (f : RankState K → ℝ) :
    ∑ s', stepMass p (some ⟨t, w⟩) s' * f (stateRank s') =
      ∑ l, rankStep p (stateRank (some ⟨t, w⟩)) l * f l := by
  classical
  by_cases hleaf : w.length + 1 = K
  · rw [sum_stepMass_leaf p t w ht hleaf]
    by_cases hK : K = 1
    · subst K
      have hw : w.length = 0 := by have := w.length_lt; omega
      have htop : stateRank (some ⟨t, w⟩) = rankTop 1 :=
        stateRank_eq_top_of_length_eq_zero t w hw
      have hpos : 0 < (rankTop 1).val := by simp
      rw [htop, rankStep_weighted_top hpos]
      have hdown : rankDown (rankTop 1) hpos = rankZero 1 := by
        apply Fin.ext
        rfl
      have herase : stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w.erase⟩) =
          rankTop 1 := by
        rw [stateRank_erase_eq_self_of_length_eq_zero _ w hw]
        exact stateRank_eq_top_of_length_eq_zero _ w hw
      rw [hdown, herase]
    · have hKgt : 1 < K := by have := NeZero.pos K; omega
      have hval : (stateRank (some ⟨t, w⟩)).val = 1 := stateRank_leaf_val t w hleaf
      have h0 : (stateRank (some ⟨t, w⟩)).val ≠ 0 := by rw [hval]; omega
      have htop : (stateRank (some ⟨t, w⟩)).val ≠ K := by rw [hval]; omega
      rw [rankStep_weighted_interior _ h0 htop]
      have hpos : 0 < (stateRank (some ⟨t, w⟩)).val := Nat.pos_of_ne_zero h0
      have hdown : rankDown (stateRank (some ⟨t, w⟩)) hpos = rankZero K := by
        apply Fin.ext
        change (stateRank (some ⟨t, w⟩)).val - 1 = 0
        rw [hval]
      have hw : w.length ≠ 0 := by have := w.length_lt; omega
      have hlt : (stateRank (some ⟨t, w⟩)).val < K := by rw [hval]; omega
      simp only [stateRank_countdownPred, hdown,
        stateRank_erase_eq_rankUp (countdownPred t (Nat.pos_of_ne_zero ht)) w hw hlt]
  · have happ : w.length + 1 < K := by have := w.length_lt; omega
    rw [sum_stepMass_ordinary p t w ht hleaf]
    by_cases hw : w.length = 0
    · have htop : stateRank (some ⟨t, w⟩) = rankTop K :=
        stateRank_eq_top_of_length_eq_zero t w hw
      have hpos : 0 < (rankTop K).val := by simp [rankTop, NeZero.pos K]
      rw [htop, rankStep_weighted_top hpos]
      have hpos' : 0 < (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w⟩)).val := by
        change 0 < K - w.length
        rw [hw]
        exact NeZero.pos K
      have hfalse := stateRank_append_eq_rankDown
        (countdownPred t (Nat.pos_of_ne_zero ht)) w false happ hpos'
      have htrue := stateRank_append_eq_rankDown
        (countdownPred t (Nat.pos_of_ne_zero ht)) w true happ hpos'
      have herase := stateRank_erase_eq_self_of_length_eq_zero
        (countdownPred t (Nat.pos_of_ne_zero ht)) w hw
      have htop' : stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w⟩) = rankTop K :=
        stateRank_eq_top_of_length_eq_zero _ w hw
      simp only [hfalse, htrue, herase, htop']
      ring
    · have h0 : (stateRank (some ⟨t, w⟩)).val ≠ 0 := by
        change K - w.length ≠ 0
        omega
      have htop : (stateRank (some ⟨t, w⟩)).val ≠ K := by
        change K - w.length ≠ K
        have := NeZero.pos K
        omega
      rw [rankStep_weighted_interior _ h0 htop]
      have hpos : 0 < (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w⟩)).val := by
        change 0 < K - w.length
        omega
      have hlt : (stateRank (some ⟨countdownPred t (Nat.pos_of_ne_zero ht), w⟩)).val < K := by
        change K - w.length < K
        have := NeZero.pos K
        omega
      have hfalse := stateRank_append_eq_rankDown
        (countdownPred t (Nat.pos_of_ne_zero ht)) w false happ hpos
      have htrue := stateRank_append_eq_rankDown
        (countdownPred t (Nat.pos_of_ne_zero ht)) w true happ hpos
      have herase := stateRank_erase_eq_rankUp
        (countdownPred t (Nat.pos_of_ne_zero ht)) w hw hlt
      simp only [stateRank_countdownPred, hfalse, htrue, herase]
      ring

lemma stateLabel_eq_pred_of_stepMass_pos {T K : ℕ} [NeZero K] {p : ℝ}
    {s s' : State T K} (h : 0 < stepMass p s s') (hs : s ≠ none) (hs' : s' ≠ none) :
    stateLabel s' + 1 = stateLabel s := by
  classical
  cases s with
  | none => exact (hs rfl).elim
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · by_cases h0 : s' = none
        · subst s'
          exact (hs' rfl).elim
        · simp [stepMass, ht, h0] at h
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        by_cases hleaf : w.length + 1 = K
        · by_cases h0 : s' = none
          · subst s'
            exact (hs' rfl).elim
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
              · by_cases hnone : s' = none
                · subst s'
                  exact (hs' rfl).elim
                · simp [stepMass, ht, hleaf, h0, h1, he] at h

lemma hitProb_state_le_rank {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Fin T) (w : Word K) (n : ℕ)
    (hn : n < t.val + 1) :
    hitProb (stepMass p) (fun s => s = none) (some ⟨t, w⟩) n ≤
      hitProb (rankStep p) (fun k => k = rankZero K) (stateRank (some ⟨t, w⟩)) n := by
  classical
  induction n generalizing t w with
  | zero =>
      rw [hitProb_zero, ite_eq_right (Option.some_ne_none _)]
      exact hitProb_nonneg (rankStep_nonneg hp0 hp1) _ _ _
  | succ n ih =>
      have hn' : n < t.val := by omega
      have ht : t.val ≠ 0 := by omega
      rw [hitProb_succ (stepMass_total p), ite_eq_right (Option.some_ne_none _),
        hitProb_succ (rankStep_total p),
        ite_eq_right (stateRank_some_ne_zero (⟨t, w⟩ : Σ _ : Fin T, Word K))]
      calc
        ∑ s', stepMass p (some ⟨t, w⟩) s' *
            hitProb (stepMass p) (fun s => s = none) s' n
            ≤ ∑ s', stepMass p (some ⟨t, w⟩) s' *
              hitProb (rankStep p) (fun k => k = rankZero K) (stateRank s') n := by
          apply Finset.sum_le_sum
          intro s' _
          by_cases hzero : stepMass p (some ⟨t, w⟩) s' = 0
          · simp [hzero]
          · have hpos : 0 < stepMass p (some ⟨t, w⟩) s' :=
              lt_of_le_of_ne (stepMass_nonneg hp0 hp1 _ _) (Ne.symm hzero)
            apply mul_le_mul_of_nonneg_left _ (stepMass_nonneg hp0 hp1 _ _)
            cases s' with
            | none =>
                simp only [stateRank_none]
                rw [hitProb_eq_one (stepMass_total p) (fun s : State T K => s = none) none rfl n,
                  hitProb_eq_one (rankStep_total p) (fun k : RankState K => k = rankZero K)
                    (rankZero K) rfl n]
            | some x =>
                apply ih x.1 x.2
                have hlabel := stateLabel_eq_pred_of_stepMass_pos hpos
                  (s := some ⟨t, w⟩) (s' := some x) (by simp) (by simp)
                change x.1.val + 1 + 1 = t.val + 1 at hlabel
                omega
        _ = ∑ l, rankStep p (stateRank (some ⟨t, w⟩)) l *
              hitProb (rankStep p) (fun k => k = rankZero K) l n :=
          sum_stepMass_stateRank p t w ht
            (fun l => hitProb (rankStep p) (fun k => k = rankZero K) l n)

def topLayer {T : ℕ} (hT : 0 < T) : Fin T := ⟨T - 1, by omega⟩

@[simp] lemma topLayer_val {T : ℕ} (hT : 0 < T) : (topLayer hT).val = T - 1 := rfl

def topRoot {T K : ℕ} [NeZero K] (hT : 0 < T) : State T K :=
  some ⟨topLayer hT, Word.empty K⟩

lemma stateRank_topRoot {T K : ℕ} [NeZero K] (hT : 0 < T) :
    stateRank (topRoot hT) = rankTop K := by
  exact stateRank_empty (topLayer hT)

lemma hitProb_topRoot_le_rankTop {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hT : 0 < T) (w : Word K) (n : ℕ)
    (hn : n < T) :
    hitProb (stepMass p) (fun s => s = none)
        (some ⟨topLayer hT, w⟩) n ≤
      hitProb (rankStep p) (fun k => k = rankZero K)
        (stateRank (some ⟨topLayer hT, w⟩)) n := by
  apply hitProb_state_le_rank hp0 hp1
  simp only [topLayer_val]
  omega

lemma hitProb_topRoot_le_mul_power {T K : ℕ} [NeZero K] {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (hK : 0 < K)
    (hT : 0 < T) (n : ℕ) (hn : n < T) :
    hitProb (stepMass p) (fun s => s = none) (topRoot (K := K) hT) n ≤
      (n : ℝ) * ρ ^ (K - 1) := by
  have hcompare := hitProb_state_le_rank hp0 hp1 (topLayer hT) (Word.empty K) n (by
    simp only [topLayer_val]
    omega)
  rw [stateRank_empty] at hcompare
  exact hcompare.trans (hitProb_rankTop_le_mul_power hK hp0 hp1 hqne hρ hρ0 n)

lemma expectedHitAge_topRoot_succ_lower {K : ℕ} [NeZero K] {p ρ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqne : 1 - p ≠ 0)
    (hρ : ρ = p / (1 - p)) (hρ0 : 0 ≤ ρ) (hK : 0 < K) (n : ℕ)
    (hn : (n : ℝ) * ρ ^ (K - 1) ≤ 1 / 4) :
    3 * ((n + 1 : ℕ) : ℝ) / 4 ≤
      expectedHitAge (stepMass p) (fun s => s = none)
        (topRoot (T := n + 1) (K := K) (by omega)) (n + 1) := by
  classical
  let x : State (n + 1) K := topRoot (by omega)
  change 3 * ((n + 1 : ℕ) : ℝ) / 4 ≤
    expectedHitAge (stepMass p) (fun s => s = none) x (n + 1)
  have hP0 : ∀ s s' : State (n + 1) K, 0 ≤ stepMass p s s' :=
    stepMass_nonneg hp0 hp1
  have hhit0 := hitProb_topRoot_le_mul_power (T := n + 1) (K := K)
    hp0 hp1 hqne hρ hρ0 hK (by omega) n (by omega)
  have hhit : hitProb (stepMass p) (fun s => s = none) x n ≤ 1 / 4 :=
    hhit0.trans hn
  have hlower := expectedHitAge_lower hP0 (stepMass_total p)
    (fun s : State (n + 1) K => s = none) x n
  have hid := expectedHitAge_succ_eq (stepMass_total p)
    (fun s : State (n + 1) K => s = none) x n
  calc
    3 * ((n + 1 : ℕ) : ℝ) / 4 = ((n + 1 : ℕ) : ℝ) * (1 - 1 / 4) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * (1 - hitProb (stepMass p) (fun s => s = none) x n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = (n : ℝ) * (1 - hitProb (stepMass p) (fun s => s = none) x n) +
        (1 - hitProb (stepMass p) (fun s => s = none) x n) := by push_cast; ring
    _ ≤ expectedHitAge (stepMass p) (fun s => s = none) x n +
        (1 - hitProb (stepMass p) (fun s => s = none) x n) :=
      add_le_add hlower le_rfl
    _ = expectedHitAge (stepMass p) (fun s => s = none) x (n + 1) := by
      rw [hid]
      ring

lemma stateLabel_eq_zero_iff {T K : ℕ} (s : State T K) :
    stateLabel s = 0 ↔ s = none := by
  cases s <;> simp [stateLabel]

lemma stateLabel_topRoot {T K : ℕ} [NeZero K] (hT : 0 < T) :
    stateLabel (topRoot (K := K) hT) = T := by
  simp [topRoot, stateLabel]
  omega

lemma hits_of_mass_pos_of_stateLabel_le {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {s : State T K}
    (xs : FinPath (State T K) s n) (hmass : 0 < mass (stepMass p) xs)
    (hlabel : stateLabel s ≤ n) : Hits (fun s => s = none) xs := by
  classical
  induction xs with
  | nil x =>
      have hx : stateLabel x = 0 := by omega
      exact (stateLabel_eq_zero_iff x).mp hx
  | cons x y xs ih =>
      have hP : 0 < stepMass p x y :=
        pos_of_mul_pos_left hmass (mass_nonneg (stepMass_nonneg hp0 hp1) xs)
      have htail : 0 < mass (stepMass p) xs :=
        pos_of_mul_pos_right hmass (stepMass_nonneg hp0 hp1 x y)
      by_cases hx : x = none
      · exact Or.inl hx
      · apply Or.inr
        apply ih htail
        have hlt := stateLabel_lt_of_stepMass_pos hP hx
        omega

lemma hits_topRoot_of_mass_pos {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hT : 0 < T)
    (xs : FinPath (State T K) (topRoot (K := K) hT) T)
    (hmass : 0 < mass (stepMass p) xs) : Hits (fun s => s = none) xs := by
  apply hits_of_mass_pos_of_stateLabel_le hp0 hp1 xs hmass
  rw [stateLabel_topRoot]

end

end KiwiLean.S0333
