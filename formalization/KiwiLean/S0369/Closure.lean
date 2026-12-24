import KiwiLean.S0369.Aspect

namespace KiwiLean.S0369

open Finset

variable {α : Type*} [Add α] [DecidableEq α]

def genericFullSum (A B : Finset α) : Finset α :=
  (A.product B).image (fun p ↦ p.1 + p.2)

def genericRestrictedSum (G : Finset (α × α)) : Finset α :=
  G.image (fun p ↦ p.1 + p.2)

theorem genericFullSum_card_le (A B : Finset α) (G : Finset (α × α))
    (hG : G ⊆ A.product B) :
    (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
      ((A.product B).card - G.card) := by
  have hunion : G ∪ (A.product B \ G) = A.product B :=
    Finset.union_sdiff_of_subset hG
  have hfull : genericFullSum A B = genericRestrictedSum G ∪
      ((A.product B \ G).image (fun p ↦ p.1 + p.2)) := by
    rw [genericFullSum, genericRestrictedSum, ← Finset.image_union]
    congr 1
    exact hunion.symm
  have hcard : ((A.product B \ G).card) = (A.product B).card - G.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG]
  have hmain : (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
      ((A.product B \ G).image (fun p ↦ p.1 + p.2)).card := by
    rw [hfull]
    exact Finset.card_union_le _ _
  calc
    (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
        ((A.product B \ G).image (fun p ↦ p.1 + p.2)).card := hmain
    _ ≤ (genericRestrictedSum G).card + (A.product B \ G).card :=
      Nat.add_le_add_left Finset.card_image_le _
    _ = (genericRestrictedSum G).card + ((A.product B).card - G.card) := by rw [hcard]

theorem s0369_arbitrary_triple_upper (A B : Finset α) (G : Finset (α × α))
    (hG : G ⊆ A.product B) (_hBA : B.card ≤ A.card) {ε : ℝ}
    (hdensity : (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ))
    (hsmall : (genericRestrictedSum G).card < A.card) :
    ((genericFullSum A B).card : ℝ) ≤ (1 + ε * (B.card : ℝ)) * (A.card : ℝ) := by
  have hGcard : G.card ≤ (A.product B).card := Finset.card_le_card hG
  have hrestrict : (genericRestrictedSum G).card ≤ A.card := Nat.le_of_lt hsmall
  have hnat := (genericFullSum_card_le A B G hG).trans
    (Nat.add_le_add_right hrestrict ((A.product B).card - G.card))
  have hcast : ((genericFullSum A B).card : ℝ) ≤ (A.card : ℝ) +
      (((A.product B).card - G.card : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Finset.product_eq_sprod] at hGcard hcast
  rw [Finset.card_product] at hGcard hcast
  rw [Nat.cast_sub hGcard] at hcast
  push_cast at hcast
  have hdrop : ((A.card : ℝ) * (B.card : ℝ) - (G.card : ℝ)) ≤
      ε * (A.card : ℝ) * (B.card : ℝ) := by linarith
  calc
    ((genericFullSum A B).card : ℝ) ≤ (A.card : ℝ) +
        ((A.card : ℝ) * (B.card : ℝ) - (G.card : ℝ)) := hcast
    _ ≤ (A.card : ℝ) + ε * (A.card : ℝ) * (B.card : ℝ) := by linarith
    _ = (1 + ε * (B.card : ℝ)) * (A.card : ℝ) := by ring

theorem no_uniform_constants_density (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c C : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ (m q : ℕ), ∃ (_ : 2 ≤ q),
      δ * ((q : ℝ) ^ (m + 1 + 1) * ((m : ℝ) + 1 + 1)) ≤
          ((graphPairs (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) ∧
      ((graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) < (q : ℝ) ^ (m + 1 + 1) ∧
      (∀ (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1))),
        c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ) →
        c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        C * (q : ℝ) ^ (m + 1 + 1) < ((fullSum A I).card : ℝ)) := by
  have h := no_uniform_constants (1 - δ) (by linarith) (by linarith) c C hc0 hc1
  rcases h with ⟨m, q, hq, hdensity, hsum, hrect⟩
  have heq : 1 - (1 - δ) = δ := by ring
  rw [heq] at hdensity
  exact ⟨m, q, hq, hdensity, hsum, hrect⟩

theorem s0369_arbitrary_triple_upper_rectangles (A B : Finset α) (G : Finset (α × α))
    (hG : G ⊆ A.product B) (_hBA : B.card ≤ A.card) {c ε : ℝ}
    (_hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdensity : (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ))
    (hsmall : (genericRestrictedSum G).card < A.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      c * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ c * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      ((genericFullSum A' B').card : ℝ) ≤ (1 + ε * (B.card : ℝ)) * (A.card : ℝ) := by
  refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, ?_, ?_,
    s0369_arbitrary_triple_upper A B G hG _hBA hdensity hsmall⟩
  · have h := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ (A.card : ℝ) by positivity)
    simpa using h
  · have h := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ (B.card : ℝ) by positivity)
    simpa using h

/-- **The ranked lower example at every density.** For every dimension and `0 < ε < 1`, the digit
box with `q = ceil(1/ε)` is admissible at density `1-ε`, has strict restricted sumset `< |A|` and
`|B| ≤ |A|`, and every retained rectangle has the exact ranked `(c^3/32)(1+εn)|A|` lower bound. -/
theorem ranked_lower_example (m : ℕ) {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ q : ℕ, 2 ≤ q ∧ 1 ≤ ε * (q : ℝ) ∧ ε * (q : ℝ) ≤ 2 ∧
      (1 - ε) * ((q : ℝ) ^ (m + 1 + 1) * ((m + 1 + 1 : ℕ) : ℝ)) ≤
        ((graphPairs (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
          (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) ∧
      (graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card < q ^ (m + 1 + 1) ∧
      (m + 1 + 1) ≤ q ^ (m + 1 + 1) ∧
      ∀ (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1))),
        c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ) →
        c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        (c ^ 3 / 32) * (1 + ε * ((m + 1 + 1 : ℕ) : ℝ)) * (q : ℝ) ^ (m + 1 + 1) ≤
          ((fullSum A I).card : ℝ) := by
  let q : ℕ := ⌈1 / ε⌉₊
  have hqreal : 1 / ε ≤ (q : ℝ) := Nat.le_ceil _
  have hqlt : (q : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    simpa using hε1
  have hq1 : 1 < (q : ℝ) := hinv.trans_le hqreal
  have hq1nat : 1 < q := by exact_mod_cast hq1
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hεq1 : 1 ≤ ε * (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hqreal hε0.le
    calc
      1 = ε * (1 / ε) := by field_simp
      _ ≤ ε * (q : ℝ) := h
  have hεq2 : ε * (q : ℝ) ≤ 2 := by
    have h := mul_lt_mul_of_pos_left hqlt hε0
    have hid : ε * (1 / ε + 1) = 1 + ε := by field_simp
    rw [hid] at h
    linarith
  have hdensity := card_graphPairs_ge (m + 1) q hq2 hεq1
  have hcard : (m + 1 + 1) ≤ q ^ (m + 1 + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq2 (m + 1 + 1))
  refine ⟨q, hq2, hεq1, hεq2, ?_, graphSum_card_lt (m + 1 + 1) q hq2, hcard, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using hdensity
  · intro A I hA hI
    have hstrong := lower_bound_strong hq2 hc0 hc1 A I hA hI
    have hεdiv : ε ≤ 2 / (q : ℝ) := by
      apply (le_div_iff₀ hq0).mpr
      nlinarith
    have hscale : 1 + ε * ((m + 1 + 1 : ℕ) : ℝ) ≤
        2 * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hεdiv
        (show 0 ≤ ((m + 1 + 1 : ℕ) : ℝ) by positivity)
      calc
        1 + ε * ((m + 1 + 1 : ℕ) : ℝ) ≤
            1 + (2 / (q : ℝ)) * ((m + 1 + 1 : ℕ) : ℝ) := by linarith
        _ ≤ 2 + (2 / (q : ℝ)) * ((m + 1 + 1 : ℕ) : ℝ) := by linarith
        _ = 2 * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) := by ring
    calc
      (c ^ 3 / 32) * (1 + ε * ((m + 1 + 1 : ℕ) : ℝ)) * (q : ℝ) ^ (m + 1 + 1) =
          (1 + ε * ((m + 1 + 1 : ℕ) : ℝ)) *
            ((c ^ 3 / 32) * (q : ℝ) ^ (m + 1 + 1)) := by ring
      _ ≤ (2 * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ))) *
            ((c ^ 3 / 32) * (q : ℝ) ^ (m + 1 + 1)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (c ^ 3 / 16) * (1 + ((m + 1 + 1 : ℕ) : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ (m + 1 + 1) := by ring
      _ ≤ ((fullSum A I).card : ℝ) := hstrong

theorem ranked_lower_example_one {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ q : ℕ, 2 ≤ q ∧ 1 ≤ ε * (q : ℝ) ∧ ε * (q : ℝ) ≤ 2 ∧
      (1 - ε) * ((q : ℝ) ^ 1 * ((1 : ℕ) : ℝ)) ≤
        ((graphPairs (Finset.univ : Finset (Fin 1 → Fin q))
          (Finset.univ : Finset (Fin 1))).card : ℝ) ∧
      (graphSum (Finset.univ : Finset (Fin 1 → Fin q))
        (Finset.univ : Finset (Fin 1))).card < q ^ 1 ∧
      1 ≤ q ^ 1 ∧
      ∀ (A : Finset (Fin 1 → Fin q)) (I : Finset (Fin 1)),
        c * (q : ℝ) ^ 1 ≤ (A.card : ℝ) →
        c * ((1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        (c ^ 3 / 32) * (1 + ε * ((1 : ℕ) : ℝ)) * (q : ℝ) ^ 1 ≤
          ((fullSum A I).card : ℝ) := by
  let q : ℕ := ⌈1 / ε⌉₊
  have hqreal : 1 / ε ≤ (q : ℝ) := Nat.le_ceil _
  have hqlt : (q : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    simpa using hε1
  have hq1 : 1 < (q : ℝ) := hinv.trans_le hqreal
  have hq1nat : 1 < q := by exact_mod_cast hq1
  have hq2 : 2 ≤ q := by omega
  have hεq1 : 1 ≤ ε * (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hqreal hε0.le
    calc
      1 = ε * (1 / ε) := by field_simp
      _ ≤ ε * (q : ℝ) := h
  have hεq2 : ε * (q : ℝ) ≤ 2 := by
    have h := mul_lt_mul_of_pos_left hqlt hε0
    have hid : ε * (1 / ε + 1) = 1 + ε := by field_simp
    rw [hid] at h
    linarith
  have hdensity := card_graphPairs_ge 0 q hq2 hεq1
  refine ⟨q, hq2, hεq1, hεq2, ?_, graphSum_card_lt 1 q hq2, by simpa using (show 1 ≤ q by omega), ?_⟩
  · simpa using hdensity
  · intro A I hA hI
    have hIpos : 0 < I.card := by
      by_contra hn
      have hz : I.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hz] at hI
      simp at hI
      linarith
    have hIle : I.card ≤ 1 := by simpa using Finset.card_le_univ I
    have hIcard : I.card = 1 := by omega
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simp [hIcard])
    have hfull : fullSum A I = A.image (fun a ↦ addE a 0) := by
      rw [hIuniv]
      ext x
      simp [fullSum]
    have hcard : (fullSum A I).card = A.card := by
      rw [hfull, Finset.card_image_of_injective _ (addE_injective 0)]
    have hc3 : c ^ 3 ≤ c := by
      have h := mul_le_mul_of_nonneg_left (show c ^ 2 ≤ 1 by nlinarith) hc0.le
      nlinarith
    have hcoef : (c ^ 3 / 32) * (1 + ε) ≤ c := by nlinarith
    rw [hcard]
    calc
      (c ^ 3 / 32) * (1 + ε * ((1 : ℕ) : ℝ)) * (q : ℝ) ^ 1 =
          ((c ^ 3 / 32) * (1 + ε)) * (q : ℝ) := by push_cast; ring
      _ ≤ c * (q : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (A.card : ℝ) := by simpa using hA

theorem ranked_lower_example_all (n : ℕ) (hn : 1 ≤ n) {c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ q : ℕ, 2 ≤ q ∧ 1 ≤ ε * (q : ℝ) ∧ ε * (q : ℝ) ≤ 2 ∧
      (1 - ε) * ((q : ℝ) ^ n * (n : ℝ)) ≤
        ((graphPairs (Finset.univ : Finset (Fin n → Fin q))
          (Finset.univ : Finset (Fin n))).card : ℝ) ∧
      (graphSum (Finset.univ : Finset (Fin n → Fin q))
        (Finset.univ : Finset (Fin n))).card < q ^ n ∧
      n ≤ q ^ n ∧
      ∀ (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)),
        c * (q : ℝ) ^ n ≤ (A.card : ℝ) →
        c * (n : ℝ) ≤ (I.card : ℝ) →
        (c ^ 3 / 32) * (1 + ε * (n : ℝ)) * (q : ℝ) ^ n ≤
          ((fullSum A I).card : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => simpa using ranked_lower_example_one hc0 hc1 hε0 hε1
      | succ n =>
          simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using
            ranked_lower_example n hc0 hc1 hε0 hε1

structure S0369MinimaxClosure where
  lower : ∀ (n : ℕ), 1 ≤ n → ∀ {c ε : ℝ}, 0 < c → c ≤ 1 → 0 < ε → ε < 1 →
    ∃ q : ℕ, 2 ≤ q ∧ 1 ≤ ε * (q : ℝ) ∧ ε * (q : ℝ) ≤ 2 ∧
      (1 - ε) * ((q : ℝ) ^ n * (n : ℝ)) ≤
        ((graphPairs (Finset.univ : Finset (Fin n → Fin q))
          (Finset.univ : Finset (Fin n))).card : ℝ) ∧
      (graphSum (Finset.univ : Finset (Fin n → Fin q))
        (Finset.univ : Finset (Fin n))).card < q ^ n ∧
      n ≤ q ^ n ∧
      ∀ (A : Finset (Fin n → Fin q)) (I : Finset (Fin n)),
        c * (q : ℝ) ^ n ≤ (A.card : ℝ) →
        c * (n : ℝ) ≤ (I.card : ℝ) →
        (c ^ 3 / 32) * (1 + ε * (n : ℝ)) * (q : ℝ) ^ n ≤
          ((fullSum A I).card : ℝ)
  upper : ∀ {α : Type} [Add α] [DecidableEq α] (A B : Finset α) (G : Finset (α × α)),
    G ⊆ A.product B → B.card ≤ A.card → ∀ {ε : ℝ},
    (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ) →
    (genericRestrictedSum G).card < A.card →
    ((genericFullSum A B).card : ℝ) ≤ (1 + ε * (B.card : ℝ)) * (A.card : ℝ)
  upperRectangles : ∀ {α : Type} [Add α] [DecidableEq α] (A B : Finset α) (G : Finset (α × α)),
    G ⊆ A.product B → B.card ≤ A.card → ∀ {c ε : ℝ}, 0 < c → c ≤ 1 →
    (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ) →
    (genericRestrictedSum G).card < A.card →
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      c * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ c * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      ((genericFullSum A' B').card : ℝ) ≤ (1 + ε * (B.card : ℝ)) * (A.card : ℝ)

theorem s0369_minimax_closure : S0369MinimaxClosure where
  lower := ranked_lower_example_all
  upper := by
    intro α _ _ A B G hG hBA ε hdensity hsmall
    exact s0369_arbitrary_triple_upper A B G hG hBA hdensity hsmall
  upperRectangles := by
    intro α _ _ A B G hG hBA c ε hc0 hc1 hdensity hsmall
    exact s0369_arbitrary_triple_upper_rectangles A B G hG hBA hc0 hc1 hdensity hsmall

def S0369NegativeAnswer : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (c C : ℝ), 0 < c → c ≤ 1 →
    ∃ (m q : ℕ), ∃ (_ : 2 ≤ q),
      δ * ((q : ℝ) ^ (m + 1 + 1) * ((m : ℝ) + 1 + 1)) ≤
          ((graphPairs (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) ∧
      ((graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) < (q : ℝ) ^ (m + 1 + 1) ∧
      (∀ (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1))),
        c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ) →
        c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        C * (q : ℝ) ^ (m + 1 + 1) < ((fullSum A I).card : ℝ))

def S0369AspectAnswer : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (c C : ℝ), 0 < c → c ≤ 1 →
    ∀ (ω : ℕ → ℕ), (∀ K : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ ω N) →
    ∀ (K : ℕ), ∃ m q H L : ℕ, 2 ≤ q ∧ 1 ≤ H ∧ 1 ≤ L
      ∧ δ * ((allA (m + 1 + 1) q (H * L)).card : ℝ) * ((allB (m + 1 + 1) L).card : ℝ)
          ≤ ((edges (m + 1 + 1) q (H * L) L).card : ℝ)
      ∧ (prodSum (m + 1 + 1) q (H * L) L).card < (allA (m + 1 + 1) q (H * L)).card
      ∧ (∀ (A' : Finset (RowA (m + 1 + 1) q (H * L))) (B' : Finset (RowB (m + 1 + 1) L)),
            c * ((allA (m + 1 + 1) q (H * L)).card : ℝ) ≤ (A'.card : ℝ) →
            c * ((allB (m + 1 + 1) L).card : ℝ) ≤ (B'.card : ℝ) →
            C * ((allA (m + 1 + 1) q (H * L)).card : ℝ) < ((fullRect A' B').card : ℝ))
      ∧ K * (allB (m + 1 + 1) L).card < (allA (m + 1 + 1) q (H * L)).card
      ∧ (allA (m + 1 + 1) q (H * L)).card ≤ ω ((allB (m + 1 + 1) L).card) * (allB (m + 1 + 1) L).card
      ∧ (allB (m + 1 + 1) L).card ≤ (allA (m + 1 + 1) q (H * L)).card

structure S0369RankedClosure where
  minimax : S0369MinimaxClosure
  negative : S0369NegativeAnswer
  aspect : S0369AspectAnswer

theorem s0369_ranked_closure : S0369RankedClosure where
  minimax := s0369_minimax_closure
  negative := no_uniform_constants_density
  aspect := by
    intro δ hδ0 hδ1 c C hc0 hc1 ω hω K
    exact aspect_ratio_failure_divergent δ hδ0 hδ1 c C hc0 hc1 K ω hω

#print axioms KiwiLean.S0369.s0369_minimax_closure
#print axioms KiwiLean.S0369.s0369_ranked_closure
#print axioms KiwiLean.S0369.ranked_lower_example_one
#print axioms KiwiLean.S0369.ranked_lower_example_all
#print axioms KiwiLean.S0369.ranked_lower_example
#print axioms KiwiLean.S0369.genericFullSum_card_le
#print axioms KiwiLean.S0369.s0369_arbitrary_triple_upper
#print axioms KiwiLean.S0369.s0369_arbitrary_triple_upper_rectangles
#print axioms KiwiLean.S0369.no_uniform_constants_density

end KiwiLean.S0369
