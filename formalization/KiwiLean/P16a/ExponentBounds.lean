module

public import KiwiLean.P16a.Exponent

/-! Numerical bounds for the thinning and random-pool arguments. The tail
index set contains the positions above the cutoff after removing the two
largest exponents x and y. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset
noncomputable section

variable {ι : Type} {T : Finset ι} {a : ι → ℝ} {x y z θ η ε b C : ℝ}

/-- The two largest exponents have mean at least the overall mean. -/
lemma profile_bound (b : ℝ) (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (htotal : x + y + ∑ i ∈ T, a i ≤ C) :
    (x + y) / 2 + ∑ i ∈ T, (a i - b) ≤
      C * (1 - 1 / (T.card + 2 : ℝ)) - T.card * b := by
  let S := x + y + ∑ i ∈ T, a i
  have hp : 0 < (T.card : ℝ) + 2 := by positivity
  have ht := sum_le_card_nsmul T a ((x + y) / 2) (fun i hi ↦ by linarith [htail i hi])
  rw [nsmul_eq_mul] at ht
  have havg : S / (T.card + 2 : ℝ) ≤ (x + y) / 2 := by
    rw [div_le_iff₀ hp]
    unfold S
    linarith only [ht]
  have hpos : 0 ≤ 1 - 1 / (T.card + 2 : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) T.card]
  have he := mul_le_mul_of_nonneg_right htotal hpos
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold S at havg
  rw [mul_sub, mul_one, mul_one_div] at he
  linarith only [he, havg]

/-- Direct application of the thinning criterion to products at most n.
Every nonempty tail has slack at least ε. -/
lemma direct_profile_bound (θ : ℝ) (hε : 0 ≤ ε) (hnt : 0 < T.card)
    (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (htotal : x + y + ∑ i ∈ T, a i ≤ 1) :
    (x + y) / 2 + ∑ i ∈ T, (a i - (D θ + ε)) ≤ θ - ε := by
  have h := D_budget_slack θ (show 3 ≤ T.card + 2 by omega) hε
  push_cast at h
  exact (profile_bound _ hxy htail htotal).trans (by simpa only [one_mul, add_sub_cancel_right] using h)

/-- The cutoff used for the union of two terminal supports, before adding ε. -/
def terminal (θ : ℝ) : ℝ := (3 - 5 * θ) / 4

/-- After paying for the length of a path between terminals, the cost is
exactly the chain exponent. -/
lemma terminal_lift (θ : ℝ) : terminal θ + (1 / 2 - θ) = chain θ := by
  unfold terminal chain
  ring

lemma terminal_cutoff (hθ : 1 / 3 < θ) (hθ' : θ < 1 / 2)
    (hη : 0 < η) (hηε : 2 * η ≤ ε) (hε : 4 * ε < 9 * θ - 3) :
    0 < 1 - 2 * θ + 2 * η ∧ 1 - 2 * θ + 2 * η < terminal θ + ε ∧
    terminal θ + ε < θ ∧ terminal θ + ε + (1 / 2 - θ) ≤ B θ + ε := by
  have h := (terminal_lift θ).trans_le (chain_le_B hθ.le)
  unfold terminal at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Three positions above the cutoff. Two belong to the same terminal,
so the two smaller exponents sum to at most the single-terminal budget. -/
lemma terminal_three_bound (hx : x ≤ θ - η) (hyz : z ≤ y) (hs : y + z ≤ 1 - θ + η)
    (hη : η ≤ ε) (hε : 0 ≤ ε) :
    (x + y) / 2 + z - (terminal θ + ε) ≤ θ - ε / 2 := by
  unfold terminal
  linarith

/-- Four or more positions above the cutoff. The arity-four expression
dominates the others throughout the intermediate range. -/
lemma terminal_profile_bound (hθ : θ ≤ 1 / 2) (hη : 0 ≤ η) (hηε : 2 * η ≤ ε)
    (hnt : 2 ≤ T.card) (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (htotal : x + y + ∑ i ∈ T, a i ≤ 2 * (1 - θ + η)) :
    (x + y) / 2 + ∑ i ∈ T, (a i - (terminal θ + ε)) ≤ θ - ε := by
  refine (profile_bound _ hxy htail htotal).trans ?_
  have hT : (2 : ℝ) ≤ T.card := by exact_mod_cast hnt
  have hb : 0 ≤ terminal θ + ε := by unfold terminal; linarith
  have h₀ : 2 * (1 - θ + η) / (4 * (T.card + 2 : ℝ)) ≤ terminal θ + ε := by
    rw [div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left hT hb
    unfold terminal at *
    linarith only [he, hθ, hη, hηε]
  have he := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hT)
  have hid : ((T.card : ℝ) - 2) * (2 * (1 - θ + η) / (4 * (T.card + 2 : ℝ))) =
      2 * (1 - θ + η) * (1 - 1 / (T.card + 2 : ℝ)) - 2 * (1 - θ + η) * (3 / 4) := by
    have hp : 0 < (T.card : ℝ) + 2 := by positivity
    field_simp
    ring
  rw [hid] at he
  unfold terminal at *
  linarith only [he, hη, hηε]

/-- At the optimizing arity, any loss ε in the support exponent gives a
power saving at least ε in the first-moment estimate for the random pool. -/
lemma exists_pool_saving (hθ : θ < 1) (hε : 0 ≤ ε) (hb : b ≤ D θ - ε) :
    ∃ r : ℕ, 3 ≤ r ∧ D θ = term r θ ∧
      θ + ((r : ℝ) - 2) * b ≤ 1 - 1 / (r : ℝ) - ε := by
  obtain ⟨r, hr, he⟩ := D_attained hθ
  refine ⟨r, hr, he, ?_⟩
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [he, term, le_sub_iff_add_le, le_div_iff₀' (by linarith)] at hb
  linarith only [hb, mul_le_mul_of_nonneg_right hr' hε]

/-- The left side of the thinning criterion, including the prescribed padding
of both endpoints. -/
def thinningCost (T : Finset ι) (a : ι → ℝ) (x y b : ℝ) : ℝ :=
  (max x b + max y b) / 2 + ∑ i ∈ T, max (a i - b) 0

/-- It suffices to check tails consisting entirely of positions above b.
When no such position exists, the endpoint bounds alone give the slack. -/
private lemma thinningCost_le {u : ℝ} (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (hx : x ≤ u) (hb : b ≤ u)
    (h : ∀ S ⊆ T, S.Nonempty → (x + y) / 2 + ∑ i ∈ S, (a i - b) ≤ u) :
    thinningCost T a x y b ≤ u := by
  let S := T.filter fun i ↦ b < a i
  have he : (∑ i ∈ T, max (a i - b) 0) = ∑ i ∈ S, (a i - b) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [thinningCost, he]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sum_empty]
    linarith only [max_le hx hb, max_le (hxy.trans hx) hb]
  · obtain ⟨i, hi⟩ := hS
    obtain ⟨hiT, hbi⟩ := mem_filter.mp hi
    have hby := hbi.le.trans (htail i hiT)
    rw [max_eq_left (hby.trans hxy), max_eq_left hby]
    exact h S (filter_subset _ _) ⟨i, hi⟩

/-- The padded version of (1) with a quantitative margin for direct labels. -/
theorem direct_thinning (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (ha : ∀ i ∈ T, 0 ≤ a i) (htotal : x + y + ∑ i ∈ T, a i ≤ 1)
    (hx : x ≤ θ - η) (hε : 0 ≤ ε) (hb : D θ + ε ≤ θ - η) :
    thinningCost T a x y (D θ + ε) ≤ θ - min η ε := by
  apply thinningCost_le hxy htail
    (hx.trans (sub_le_sub_left (min_le_left _ _) _))
    (hb.trans (sub_le_sub_left (min_le_left _ _) _))
  intro S hs hs'
  have ht := sum_le_sum_of_subset_of_nonneg (f := a) hs (fun i hi _ ↦ ha i hi)
  exact (direct_profile_bound θ hε (card_pos.mpr hs') hxy (fun i hi ↦ htail i (hs hi))
    ((add_le_add le_rfl ht).trans htotal)).trans (sub_le_sub_left (min_le_right _ _) _)

/-- The padded version of (1) for terminal pairs. The single-terminal
budget controls the special case of exactly one tail position. -/
theorem terminal_thinning (hxy : y ≤ x) (htail : ∀ i ∈ T, a i ≤ y)
    (ha : ∀ i ∈ T, 0 ≤ a i) (htotal : x + y + ∑ i ∈ T, a i ≤ 2 * (1 - θ + η))
    (hpair : ∀ i ∈ T, y + a i ≤ 1 - θ + η)
    (hx : x ≤ θ - η) (hθ : θ ≤ 1 / 2) (hη : 0 ≤ η) (hηε : 2 * η ≤ ε)
    (hb : terminal θ + ε ≤ θ - η) :
    thinningCost T a x y (terminal θ + ε) ≤ θ - η := by
  apply thinningCost_le hxy htail hx hb
  intro S hs hs'
  rcases eq_or_lt_of_le (show 1 ≤ S.card from card_pos.mpr hs') with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h.symm
    have hi := hs (mem_singleton_self i)
    rw [sum_singleton, ← add_sub_assoc]
    exact (terminal_three_bound (ε := ε) hx (htail i hi) (hpair i hi) (by linarith) (by linarith)).trans
      (show θ - ε / 2 ≤ θ - η by linarith)
  · have ht := sum_le_sum_of_subset_of_nonneg (f := a) hs (fun i hi _ ↦ ha i hi)
    exact (terminal_profile_bound hθ hη hηε h hxy (fun i hi ↦ htail i (hs hi))
      ((add_le_add le_rfl ht).trans htotal)).trans (show θ - ε ≤ θ - η by linarith)

end
end KiwiLean.P16a
