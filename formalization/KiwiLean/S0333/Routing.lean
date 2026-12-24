import KiwiLean.S0333.Flow

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators Classical

noncomputable section

noncomputable def auxFlowAux (T K : ℕ) [NeZero K] : ℕ → ℕ → Word K → ℝ
  | 0, _, _ => 1
  | d + 1, t, w =>
      if t + 1 < T then
        if w.length = 0 then 1
        else 1 + (1 / 2) * auxFlowAux T K d (t + 1) w.erase
      else 1

noncomputable def auxVertexFlow (T K : ℕ) [NeZero K] (t : ℕ) (w : Word K) : ℝ :=
  auxFlowAux T K (T - t) t w

lemma auxFlowAux_nonneg (T K : ℕ) [NeZero K] (d t : ℕ) (w : Word K) :
    0 ≤ auxFlowAux T K d t w := by
  induction d generalizing t w with
  | zero => simp [auxFlowAux]
  | succ d ih =>
      by_cases ht : t + 1 < T
      · by_cases hw : w.length = 0
        · simp [auxFlowAux, ht, hw]
        · simp only [auxFlowAux, ht, hw, ↓reduceIte]
          have h := ih (t + 1) w.erase
          positivity
      · simp [auxFlowAux, ht]

lemma auxFlowAux_le_two (T K : ℕ) [NeZero K] (d t : ℕ) (w : Word K) :
    auxFlowAux T K d t w ≤ 2 := by
  induction d generalizing t w with
  | zero => simp [auxFlowAux]
  | succ d ih =>
      by_cases ht : t + 1 < T
      · by_cases hw : w.length = 0
        · simp [auxFlowAux, ht, hw]
        · simp only [auxFlowAux, ht, hw, ↓reduceIte]
          have h := ih (t + 1) w.erase
          linarith
      · simp [auxFlowAux, ht]

lemma auxVertexFlow_nonneg (T K : ℕ) [NeZero K] (t : ℕ) (w : Word K) :
    0 ≤ auxVertexFlow T K t w :=
  auxFlowAux_nonneg T K (T - t) t w

lemma auxVertexFlow_le_two (T K : ℕ) [NeZero K] (t : ℕ) (w : Word K) :
    auxVertexFlow T K t w ≤ 2 :=
  auxFlowAux_le_two T K (T - t) t w

lemma auxVertexFlow_eq (T K : ℕ) [NeZero K] (t : ℕ) (w : Word K) :
    auxVertexFlow T K t w =
      if t + 1 < T then
        if w.length = 0 then 1
        else 1 + (1 / 2) * auxVertexFlow T K (t + 1) w.erase
      else 1 := by
  by_cases ht : t + 1 < T
  · have hT : T - t = (T - (t + 1)) + 1 := by omega
    simp only [auxVertexFlow]
    rw [hT]
    simp [auxFlowAux, ht]
  · cases hT : T - t with
    | zero => simp [auxVertexFlow, auxFlowAux, hT, ht]
    | succ d =>
        simp only [auxVertexFlow]
        rw [hT]
        simp [auxFlowAux, ht]

noncomputable def routingFlow (T K : ℕ) [NeZero K] (s s' : State T K) : ℝ := by
  classical
  cases s with
  | none => exact 0
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · exact if s' = none then auxVertexFlow T K t.1 w else 0
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        by_cases hleaf : w.length + 1 = K
        · exact if s' = none then auxVertexFlow T K t.1 w else 0
        · have happend : w.length + 1 < K := by have := w.length_lt; omega
          exact (if s' = some ⟨countdownPred t htpos, w.append false happend⟩ then
              auxVertexFlow T K t.1 w / 2 else 0) +
            if s' = some ⟨countdownPred t htpos, w.append true happend⟩ then
              auxVertexFlow T K t.1 w / 2 else 0

lemma routingFlow_nonneg (T K : ℕ) [NeZero K] (s s' : State T K) :
    0 ≤ routingFlow T K s s' := by
  classical
  cases s with
  | none => simp [routingFlow]
  | some x =>
      rcases x with ⟨t, w⟩
      have hV : 0 ≤ auxVertexFlow T K t.1 w := auxVertexFlow_nonneg T K t.1 w
      by_cases ht : t.1 = 0
      · by_cases h0 : s' = none
        · subst s'
          simpa [routingFlow, ht] using hV
        · simp [routingFlow, ht, h0]
      · by_cases hleaf : w.length + 1 = K
        · by_cases h0 : s' = none
          · subst s'
            simpa [routingFlow, ht, hleaf] using hV
          · simp [routingFlow, ht, hleaf, h0]
        · simp [routingFlow, ht, hleaf]
          positivity

lemma sum_routingFlow_source (T K : ℕ) [NeZero K] (s : State T K) (hs : s ≠ none) :
    ∑ s', routingFlow T K s s' =
      match s with
      | none => 0
      | some ⟨t, w⟩ => auxVertexFlow T K t.1 w := by
  classical
  cases s with
  | none => exact (hs rfl).elim
  | some x =>
      rcases x with ⟨t, w⟩
      by_cases ht : t.1 = 0
      · rw [Fintype.sum_option]
        simp [routingFlow, ht]
      · by_cases hleaf : w.length + 1 = K
        · rw [Fintype.sum_option]
          simp [routingFlow, ht, hleaf]
        · have happend : w.length + 1 < K := by have := w.length_lt; omega
          rw [Fintype.sum_option]
          simp [routingFlow, ht, hleaf]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring

lemma state_append_false_ne_true {T K : ℕ} [NeZero K] {t : Fin T} {w : Word K}
    {ht : 0 < t.1} {h₁ h₂ : w.length + 1 < K} :
    (some ⟨countdownPred t ht, w.append false h₁⟩ : State T K) ≠
      some ⟨countdownPred t ht, w.append true h₂⟩ := by
  intro h
  have hw : w.append false h₁ = w.append true h₂ :=
    congrArg (fun z : Σ _ : Fin T, Word K => z.2) (Option.some.inj h)
  exact Word.append_false_ne_true w hw

lemma state_append_ne_erase {T K : ℕ} [NeZero K] {t : Fin T} {w : Word K}
    {ht : 0 < t.1} (b : Bool) {h : w.length + 1 < K} :
    (some ⟨countdownPred t ht, w.append b h⟩ : State T K) ≠
      some ⟨countdownPred t ht, w.erase⟩ := by
  intro heq
  have hw : w.append b h = w.erase :=
    congrArg (fun z : Σ _ : Fin T, Word K => z.2) (Option.some.inj heq)
  exact Word.append_ne_erase w b h hw

lemma parent_eq_of_append {T K : ℕ} [NeZero K] {t t' : Fin T} {w w' : Word K}
    {b : Bool} {ht' : 0 < t'.1} {happend : w'.length + 1 < K}
    (htime : t = countdownPred t' ht') (hword : w = w'.append b happend)
    (hw : w.length ≠ 0) :
    ∃ ht : t.1 + 1 < T, t' = countdownSucc t ht ∧ w' = w.erase := by
  have hparent : w.erase.length + 1 < K := by
    rw [Word.length_erase, ite_eq_right hw]
    have hwlt := w.length_lt
    have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
    omega
  have hlast : w.erase.append (w.last hw) hparent = w :=
    Word.append_erase_last w hw hparent
  have hi := Word.append_injective (hlast.trans hword)
  have htimeval := congrArg Fin.val htime
  rw [countdownPred_val] at htimeval
  have ht : t.1 + 1 < T := by
    have ht't := t'.2
    omega
  refine ⟨ht, ?_, hi.1.symm⟩
  apply Fin.ext
  simp only [countdownSucc_val]
  omega

lemma routingFlow_le_capacity (T K : ℕ) [NeZero K] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (s s' : State T K) :
    routingFlow T K s s' ≤ (2 / p) * stepMass p s s' := by
  classical
  have hc : 0 ≤ 2 / p := by positivity
  cases s with
  | none =>
      simp only [routingFlow]
      exact mul_nonneg hc (stepMass_nonneg hp0.le hp1 none s')
  | some x =>
      rcases x with ⟨t, w⟩
      have hV0 : 0 ≤ auxVertexFlow T K t.1 w := auxVertexFlow_nonneg T K t.1 w
      have hV2 : auxVertexFlow T K t.1 w ≤ 2 := auxVertexFlow_le_two T K t.1 w
      by_cases ht : t.1 = 0
      · by_cases h0 : s' = none
        · subst s'
          have hroute : routingFlow T K (some ⟨t, w⟩) none = auxVertexFlow T K t.1 w := by
            simp [routingFlow, ht]
          have hstep : stepMass p (some ⟨t, w⟩) none = 1 := by
            simp [stepMass, ht]
          have hp2 : 2 ≤ 2 / p := by
            apply (le_div_iff₀ hp0).mpr
            linarith
          rw [hroute, hstep]
          simpa using hV2.trans hp2
        · have hn := stepMass_nonneg hp0.le hp1 (some ⟨t, w⟩) s'
          simpa [routingFlow, ht, h0] using mul_nonneg hc hn
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        by_cases hleaf : w.length + 1 = K
        · by_cases h0 : s' = none
          · subst s'
            have hroute : routingFlow T K (some ⟨t, w⟩) none = auxVertexFlow T K t.1 w := by
              simp [routingFlow, ht, hleaf]
            have hstep : stepMass p (some ⟨t, w⟩) none = p := by
              simp [stepMass, ht, hleaf]
            have hmul : (2 / p) * p = 2 := by
              field_simp [hp0.ne']
            rw [hroute, hstep, hmul]
            exact hV2
          · have hn := stepMass_nonneg hp0.le hp1 (some ⟨t, w⟩) s'
            simpa [routingFlow, ht, hleaf, h0] using mul_nonneg hc hn
        · have happend : w.length + 1 < K := by have := w.length_lt; omega
          let F : State T K := some ⟨countdownPred t htpos, w.append false happend⟩
          let R : State T K := some ⟨countdownPred t htpos, w.append true happend⟩
          have hFR : F ≠ R := state_append_false_ne_true
          have hRF : R ≠ F := hFR.symm
          have hFE : F ≠ some ⟨countdownPred t htpos, w.erase⟩ :=
            state_append_ne_erase false
          have hRE : R ≠ some ⟨countdownPred t htpos, w.erase⟩ :=
            state_append_ne_erase true
          by_cases hF : s' = F
          · subst s'
            have hroute : routingFlow T K (some ⟨t, w⟩) F = auxVertexFlow T K t.1 w / 2 := by
              simp [routingFlow, ht, hleaf, F, R, hFR]
            have hstep : stepMass p (some ⟨t, w⟩) F = p / 2 := by
              simp [stepMass, ht, hleaf, F, R, hFR, hFE]
            have hmul : (2 / p) * (p / 2) = 1 := by
              field_simp [hp0.ne']
            rw [hroute, hstep, hmul]
            linarith
          · by_cases hR : s' = R
            · subst s'
              have hroute : routingFlow T K (some ⟨t, w⟩) R = auxVertexFlow T K t.1 w / 2 := by
                simp [routingFlow, ht, hleaf, F, R, hRF]
              have hstep : stepMass p (some ⟨t, w⟩) R = p / 2 := by
                simp [stepMass, ht, hleaf, F, R, hRF, hRE]
              have hmul : (2 / p) * (p / 2) = 1 := by
                field_simp [hp0.ne']
              rw [hroute, hstep, hmul]
              linarith
            · have hn := stepMass_nonneg hp0.le hp1 (some ⟨t, w⟩) s'
              simpa [routingFlow, ht, hleaf, F, R, hF, hR] using mul_nonneg hc hn

lemma routingFlow_target_eq_parent (T K : ℕ) [NeZero K] (t : Fin T) (w : Word K)
    (ht : t.1 + 1 < T) (hw : w.length ≠ 0) (s : State T K) :
    routingFlow T K s (some ⟨t, w⟩) =
      if s = some ⟨countdownSucc t ht, w.erase⟩ then
        auxVertexFlow T K (t.1 + 1) w.erase / 2
      else 0 := by
  classical
  cases s with
  | none => simp [routingFlow]
  | some x =>
      rcases x with ⟨t', w'⟩
      by_cases hs : (some ⟨t', w'⟩ : State T K) = some ⟨countdownSucc t ht, w.erase⟩
      · rw [ite_eq_left hs, hs]
        let tp := countdownSucc t ht
        have hp : 0 < tp.1 := by simp [tp, countdownSucc]
        have hparent : w.erase.length + 1 < K := by
          rw [Word.length_erase, ite_eq_right hw]
          have hwlt := w.length_lt
          have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
          omega
        have hleaf : ¬w.erase.length + 1 = K := by
          rw [Word.length_erase, ite_eq_right hw]
          have hwlt := w.length_lt
          have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
          omega
        have hlast : w.erase.append (w.last hw) hparent = w :=
          Word.append_erase_last w hw hparent
        cases hbit : w.last hw with
        | false =>
            have hword : w.erase.append false hparent = w := by
              rw [← hbit]
              exact hlast
            have htarget : (some ⟨t, w⟩ : State T K) =
                some ⟨countdownPred tp hp, w.erase.append false hparent⟩ := by
              rw [countdownPred_countdownSucc, hword]
            rw [htarget]
            have hwordne : w.erase.append false hparent ≠ w.erase.append true hparent :=
              Word.append_false_ne_true w.erase
            simp [routingFlow, tp, hleaf, hwordne, countdownSucc]
        | true =>
            have hword : w.erase.append true hparent = w := by
              rw [← hbit]
              exact hlast
            have htarget : (some ⟨t, w⟩ : State T K) =
                some ⟨countdownPred tp hp, w.erase.append true hparent⟩ := by
              rw [countdownPred_countdownSucc, hword]
            rw [htarget]
            have hwordne : w.erase.append true hparent ≠ w.erase.append false hparent :=
              (Word.append_false_ne_true w.erase).symm
            simp [routingFlow, tp, hleaf, hwordne, countdownSucc]
      · rw [ite_eq_right hs]
        by_cases ht0 : t'.1 = 0
        · simp [routingFlow, ht0]
        · have htpos : 0 < t'.1 := Nat.pos_of_ne_zero ht0
          by_cases hleaf : w'.length + 1 = K
          · simp [routingFlow, ht0, hleaf]
          · have happend : w'.length + 1 < K := by have := w'.length_lt; omega
            by_cases hF : (some ⟨t, w⟩ : State T K) =
                some ⟨countdownPred t' htpos, w'.append false happend⟩
            · exfalso
              apply hs
              have hsigma := Option.some.inj hF
              have htime : t = countdownPred t' htpos := congrArg Sigma.fst hsigma
              have hword : w = w'.append false happend := congrArg Sigma.snd hsigma
              obtain ⟨ht', ht'eq, hweq⟩ := parent_eq_of_append htime hword hw
              rw [ht'eq, hweq]
            · by_cases hR : (some ⟨t, w⟩ : State T K) =
                  some ⟨countdownPred t' htpos, w'.append true happend⟩
              · exfalso
                apply hs
                have hsigma := Option.some.inj hR
                have htime : t = countdownPred t' htpos := congrArg Sigma.fst hsigma
                have hword : w = w'.append true happend := congrArg Sigma.snd hsigma
                obtain ⟨ht', ht'eq, hweq⟩ := parent_eq_of_append htime hword hw
                rw [ht'eq, hweq]
              · simp [routingFlow, ht0, hleaf, hF, hR]

lemma sum_routingFlow_target_parent (T K : ℕ) [NeZero K] (t : Fin T) (w : Word K)
    (ht : t.1 + 1 < T) (hw : w.length ≠ 0) :
    ∑ s, routingFlow T K s (some ⟨t, w⟩) =
      auxVertexFlow T K (t.1 + 1) w.erase / 2 := by
  classical
  rw [Fintype.sum_option]
  rw [show routingFlow T K none (some ⟨t, w⟩) = 0 from rfl, zero_add, Fintype.sum_sigma]
  simp_rw [routingFlow_target_eq_parent T K t w ht hw]
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, ite_and]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ (countdownSucc t ht)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_ite_eq' Finset.univ w.erase]
  simp only [Finset.mem_univ, ↓reduceIte]

lemma routingFlow_eq_zero_of_no_parent (T K : ℕ) [NeZero K] (t : Fin T) (w : Word K)
    (hparent : t.1 + 1 < T → w.length = 0) (s : State T K) :
    routingFlow T K s (some ⟨t, w⟩) = 0 := by
  classical
  cases s with
  | none => rfl
  | some x =>
      rcases x with ⟨t', w'⟩
      by_cases ht0 : t'.1 = 0
      · simp [routingFlow, ht0]
      · have htpos : 0 < t'.1 := Nat.pos_of_ne_zero ht0
        by_cases hleaf : w'.length + 1 = K
        · simp [routingFlow, ht0, hleaf]
        · have happend : w'.length + 1 < K := by have := w'.length_lt; omega
          by_cases hF : (some ⟨t, w⟩ : State T K) =
              some ⟨countdownPred t' htpos, w'.append false happend⟩
          · exfalso
            have hsigma := Option.some.inj hF
            have htime := congrArg Fin.val (congrArg Sigma.fst hsigma)
            rw [countdownPred_val] at htime
            change t.1 = t'.1 - 1 at htime
            have ht : t.1 + 1 < T := by
              have ht't := t'.2
              omega
            have hw0 := hparent ht
            have hword := congrArg Sigma.snd hsigma
            have hlen := congrArg Word.length hword
            rw [Word.length_append, hw0] at hlen
            omega
          · by_cases hR : (some ⟨t, w⟩ : State T K) =
                some ⟨countdownPred t' htpos, w'.append true happend⟩
            · exfalso
              have hsigma := Option.some.inj hR
              have htime := congrArg Fin.val (congrArg Sigma.fst hsigma)
              rw [countdownPred_val] at htime
              change t.1 = t'.1 - 1 at htime
              have ht : t.1 + 1 < T := by
                have ht't := t'.2
                omega
              have hw0 := hparent ht
              have hword := congrArg Sigma.snd hsigma
              have hlen := congrArg Word.length hword
              rw [Word.length_append, hw0] at hlen
              omega
            · simp [routingFlow, ht0, hleaf, hF, hR]

lemma sum_routingFlow_target (T K : ℕ) [NeZero K] (t : Fin T) (w : Word K) :
    ∑ s, routingFlow T K s (some ⟨t, w⟩) =
      if t.1 + 1 < T then
        if w.length = 0 then 0 else auxVertexFlow T K (t.1 + 1) w.erase / 2
      else 0 := by
  classical
  by_cases ht : t.1 + 1 < T
  · by_cases hw : w.length = 0
    · have hz : ∀ s, routingFlow T K s (some ⟨t, w⟩) = 0 :=
        fun s => routingFlow_eq_zero_of_no_parent T K t w (fun _ => hw) s
      simp_rw [hz]
      simp [ht, hw]
    · rw [sum_routingFlow_target_parent T K t w ht hw]
      simp [ht, hw]
  · have hz : ∀ s, routingFlow T K s (some ⟨t, w⟩) = 0 :=
      fun s => routingFlow_eq_zero_of_no_parent T K t w (fun h => (ht h).elim) s
    simp_rw [hz]
    simp [ht]

lemma routingFlow_unitSupply (T K : ℕ) [NeZero K] (t : Fin T) (w : Word K) :
    (∑ s', routingFlow T K (some ⟨t, w⟩) s') -
      (∑ s, routingFlow T K s (some ⟨t, w⟩)) = 1 := by
  classical
  rw [sum_routingFlow_source T K (some ⟨t, w⟩) (by simp)]
  change auxVertexFlow T K t.1 w - (∑ s, routingFlow T K s (some ⟨t, w⟩)) = 1
  rw [sum_routingFlow_target]
  by_cases ht : t.1 + 1 < T
  · by_cases hw : w.length = 0
    · rw [auxVertexFlow_eq T K t.1 w]
      simp [ht, hw]
    · rw [auxVertexFlow_eq T K t.1 w]
      simp [ht, hw]
      ring
  · rw [auxVertexFlow_eq T K t.1 w]
    simp [ht]

lemma rawOutwardWeight_lower (T K : ℕ) [NeZero K] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (A : Finset (State T K)) (hA : none ∉ A) :
    (A.card : ℝ) * (p / 2) ≤ outwardWeight (stepMass p) A := by
  classical
  have hc : 0 < 2 / p := by positivity
  have h := div_card_le_rawOutwardWeight (routingFlow T K) (stepMass p) hc A
    (routingFlow_nonneg T K) (by
      intro i hi
      cases i with
      | none => exact (hA hi).elim
      | some x =>
          rcases x with ⟨t, w⟩
          exact routingFlow_unitSupply T K t w) (by
      intro i hi j hj
      exact routingFlow_le_capacity T K hp0 hp1 i j)
  have heq : (A.card : ℝ) / (2 / p) = (A.card : ℝ) * (p / 2) := by
    field_simp [hp0.ne']
  rwa [heq] at h

noncomputable def cutRatio (T K : ℕ) [NeZero K] (p : ℝ) (A : Finset (State T K)) : ℝ :=
  let n : ℝ := Fintype.card (State T K)
  (A.card * (n - A.card)) / (n * outwardWeight (stepMass p) A)

noncomputable def cutRatios (T K : ℕ) [NeZero K] (p : ℝ) : Set ℝ :=
  {x | ∃ A : Finset (State T K), A.Nonempty ∧ none ∉ A ∧ x = cutRatio T K p A}

noncomputable def cutKappa (T K : ℕ) [NeZero K] (p : ℝ) : ℝ :=
  sSup (cutRatios T K p)

lemma cutRatio_le_two_div (T K : ℕ) [NeZero K] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (A : Finset (State T K))
    (hA0 : A.Nonempty) (hA : none ∉ A) : cutRatio T K p A ≤ 2 / p := by
  classical
  have hcard : 0 < (A.card : ℝ) := by
    exact_mod_cast A.card_pos.mpr hA0
  have hrawLower := rawOutwardWeight_lower T K hp0 hp1 A hA
  have hraw : 0 < outwardWeight (stepMass p) A :=
    lt_of_lt_of_le (mul_pos hcard (by positivity)) hrawLower
  have hc : 0 ≤ 2 / p := by positivity
  have hn : 0 < (Fintype.card (State T K) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨none⟩)
  have hcardn : (A.card : ℝ) ≤ (Fintype.card (State T K) : ℝ) := by
    exact_mod_cast A.card_le_univ
  have hnum : (A.card : ℝ) * ((Fintype.card (State T K) : ℝ) - A.card) ≤
      (A.card : ℝ) * (Fintype.card (State T K) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hcard.le
    linarith
  apply (div_le_iff₀ (mul_pos hn hraw)).mpr
  calc
    (A.card : ℝ) * ((Fintype.card (State T K) : ℝ) - A.card) ≤
        (A.card : ℝ) * (Fintype.card (State T K) : ℝ) := hnum
    _ = (2 / p) * ((Fintype.card (State T K) : ℝ) *
        ((A.card : ℝ) * (p / 2))) := by
      field_simp [hp0.ne']
    _ ≤ (2 / p) * ((Fintype.card (State T K) : ℝ) * outwardWeight (stepMass p) A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrawLower hn.le) hc

lemma cutKappa_le_two_div (T K : ℕ) [NeZero T] [NeZero K] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : cutKappa T K p ≤ 2 / p := by
  classical
  let t : Fin T := ⟨0, NeZero.pos T⟩
  let w : Word K := Word.empty K
  let A : Finset (State T K) := {some ⟨t, w⟩}
  have hA0 : A.Nonempty := Finset.singleton_nonempty _
  have hA : none ∉ A := by simp [A, t, w]
  apply csSup_le (show (cutRatios T K p).Nonempty from
    ⟨cutRatio T K p A, A, hA0, hA, rfl⟩)
  rintro x ⟨B, hB0, hB, rfl⟩
  exact cutRatio_le_two_div T K hp0 hp1 B hB0 hB

lemma cutKappa_le_six (T K : ℕ) [NeZero T] [NeZero K] :
    cutKappa T K (1 / 3) ≤ 6 := by
  convert cutKappa_le_two_div T K (p := 1 / 3) (by norm_num) (by norm_num) using 1
  norm_num

end

end KiwiLean.S0333
