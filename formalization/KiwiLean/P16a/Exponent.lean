module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The polynomial exponents in the Erdős–Straus prime-support problem. The
supremum is over integral arities at least three. We extend both exponents
to the whole real line in order to state the continuity bounds globally.
-/

@[expose] public section
namespace KiwiLean.P16a
noncomputable section

/-- Contribution of uniform r-subsets of the pool of small primes. -/
def term (r : ℕ) (θ : ℝ) : ℝ := (1 - 1 / (r : ℝ) - θ) / (r - 2 : ℝ)

/-- The upper envelope of the uniform-subset exponents. -/
def D (θ : ℝ) : ℝ := sSup {y : ℝ | ∃ r : ℕ, 3 ≤ r ∧ y = term r θ}

/-- Contribution of the construction replacing quadruples by chains. -/
def chain (θ : ℝ) : ℝ := (5 - 9 * θ) / 4

/-- Taking the better of the two constructions, with the classical
square-root cap. See `B_piecewise` for the equivalent formula in the paper. -/
def B (θ : ℝ) : ℝ := min (1 / 2) (max (chain θ) (D θ))

/-- The transition point of the r and r+1 terms. -/
def crossing (r : ℕ) : ℝ := 1 - (2 * (r : ℝ) - 1) / (r * (r + 1) : ℝ)

variable {r j : ℕ} {θ φ b : ℝ}

private lemma three_cast (hr : 3 ≤ r) : (3 : ℝ) ≤ r := by exact_mod_cast hr

private lemma denom_pos (hr : 3 ≤ r) : 0 < (r : ℝ) - 2 := by linarith [three_cast hr]

private lemma terms_bdd (θ : ℝ) :
    BddAbove {y : ℝ | ∃ r : ℕ, 3 ≤ r ∧ y = term r θ} := by
  refine ⟨1 + |θ|, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  apply (div_le_iff₀ (denom_pos hr)).mpr
  have hp : 0 < (r : ℝ) := by linarith [three_cast hr]
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ (r : ℝ) - 2 by linarith [three_cast hr])
    (show 0 ≤ 1 + |θ| by positivity)
  linarith only [h, neg_le_abs θ, show 0 < 1 / (r : ℝ) by positivity]

lemma term_le_D (θ : ℝ) (hr : 3 ≤ r) : term r θ ≤ D θ :=
  le_csSup (terms_bdd θ) ⟨r, hr, rfl⟩

lemma D_le_iff : D θ ≤ b ↔ ∀ r : ℕ, 3 ≤ r → term r θ ≤ b := by
  refine ⟨fun h r hr ↦ (term_le_D θ hr).trans h, fun h ↦ ?_⟩
  apply csSup_le (show {y : ℝ | ∃ r : ℕ, 3 ≤ r ∧ y = term r θ}.Nonempty from
    ⟨_, 3, le_rfl, rfl⟩)
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- The arity inequalities needed when thinning the support labels. -/
lemma D_le_iff_budget : D θ ≤ b ↔
    ∀ r : ℕ, 3 ≤ r → 1 - 1 / (r : ℝ) - ((r : ℝ) - 2) * b ≤ θ := by
  rw [D_le_iff]
  refine forall_congr' fun r ↦ forall_congr' fun hr ↦ ?_
  rw [term, div_le_iff₀' (denom_pos hr), sub_le_comm]

/-- Every arity saves at least the common increment ε. -/
lemma D_budget_slack (θ : ℝ) (hr : 3 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 1 / (r : ℝ) - ((r : ℝ) - 2) * (D θ + ε) ≤ θ - ε := by
  have h := D_le_iff_budget.mp (le_refl (D θ)) r hr
  have he := mul_le_mul_of_nonneg_right (three_cast hr) hε
  linarith only [h, he]

lemma D_nonneg (θ : ℝ) : 0 ≤ D θ := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (θ / (-D θ) + 3)
  have he := D_le_iff_budget.mp (le_refl (D θ)) (n + 3) (by omega)
  push_cast at he
  have hp : 0 < (n : ℝ) + 3 := by positivity
  have ho : 1 / ((n : ℝ) + 3) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht := (div_lt_iff₀ (neg_pos.mpr h)).mp (show θ / (-D θ) < n by linarith)
  linarith only [he, h, ht, ho]

lemma D_pos (hθ : θ < 1) : 0 < D θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - θ))
  have hr : 3 ≤ n + 3 := by omega
  apply lt_of_lt_of_le _ (term_le_D θ hr)
  apply div_pos _ (denom_pos hr)
  have hp : 0 < (n : ℝ) + 3 := by positivity
  have he : 1 / ((n : ℝ) + 3) < 1 - θ := by
    rw [div_lt_iff₀ hp]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hθ)).mp hn, hθ]
  push_cast
  linarith only [he]

lemma D_eq_zero (hθ : 1 ≤ θ) : D θ = 0 := by
  refine le_antisymm (D_le_iff_budget.mpr ?_) (D_nonneg θ)
  intro r _
  linarith [show 0 ≤ 1 / (r : ℝ) by positivity]

lemma antitone_D : Antitone D := by
  intro θ φ h
  refine D_le_iff.mpr fun r hr ↦ le_trans ?_ (term_le_D θ hr)
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (denom_pos hr).le

lemma lipschitz_D : LipschitzWith 1 D := by
  apply LipschitzWith.of_le_add_mul
  intro θ φ
  rw [Real.dist_eq]
  norm_num
  refine D_le_iff_budget.mpr fun r hr ↦ ?_
  have h := D_budget_slack φ hr (abs_nonneg (θ - φ))
  linarith only [h, neg_le_abs (θ - φ)]

lemma continuous_D : Continuous D := lipschitz_D.continuous

lemma antitone_B : Antitone B := by
  intro θ φ h
  exact min_le_min le_rfl (max_le_max (by unfold chain; linarith) (antitone_D h))

lemma lipschitz_B : LipschitzWith (9 / 4) B := by
  have hh : LipschitzWith 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    simp
  have hc : LipschitzWith (9 / 4) chain := by
    apply LipschitzWith.of_le_add_mul
    intro θ φ
    rw [Real.dist_eq]
    norm_num [chain]
    linarith only [neg_le_abs (θ - φ)]
  have h := hh.min (hc.max lipschitz_D)
  rw [max_eq_right (by positivity), max_eq_left (by rw [le_div_iff₀ (by norm_num)]; norm_num)] at h
  exact h

lemma continuous_B : Continuous B := lipschitz_B.continuous

/-- The gap of consecutive terms is proportional to the distance from their
transition point, with a positive constant for r at least three. -/
lemma term_gap (θ : ℝ) (hr : 3 ≤ r) :
    ((r : ℝ) - 2) * ((r : ℝ) + 1 - 2) * (term r θ - term (r+1) θ) =
      crossing r - θ := by
  have hp := three_cast hr
  have h₀ : 0 < (r : ℝ) := by linarith
  have h₁ : 0 < (r : ℝ) - 2 := by linarith
  have h₂ : 0 < (r : ℝ) + 1 - 2 := by linarith
  unfold term crossing
  push_cast
  field_simp
  ring

lemma term_le_succ_iff (hr : 3 ≤ r) :
    term r θ ≤ term (r + 1) θ ↔ crossing r ≤ θ := by
  have hpos := mul_pos (denom_pos hr) (show 0 < (r : ℝ) + 1 - 2 by linarith [three_cast hr])
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ hpos, mul_zero, term_gap θ hr, sub_nonpos]

lemma succ_le_term_iff (hr : 3 ≤ r) :
    term (r + 1) θ ≤ term r θ ↔ θ ≤ crossing r := by
  have hpos := mul_pos (denom_pos hr) (show 0 < (r : ℝ) + 1 - 2 by linarith [three_cast hr])
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hpos, term_gap θ hr, sub_nonneg]

lemma crossing_lt_succ (hr : 3 ≤ r) : crossing r < crossing (r + 1) := by
  have h : 0 < (r : ℝ) := by linarith [three_cast hr]
  unfold crossing
  push_cast
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
  have he := mul_pos (show 0 < (r : ℝ) + 1 by positivity) (show 0 < (r : ℝ) - 1 by linarith [three_cast hr])
  linarith only [he]

lemma crossing_mono (hj : 3 ≤ j) (hjr : j ≤ r) : crossing j ≤ crossing r :=
  monotoneOn_nat_Ici_of_le_succ (fun _ hn ↦ (crossing_lt_succ hn).le) hj (hj.trans hjr) hjr

lemma crossing_lt_one (hr : 3 ≤ r) : crossing r < 1 := by
  have h : 0 < (r : ℝ) := by linarith [three_cast hr]
  exact sub_lt_self _ (div_pos (by linarith [three_cast hr]) (by positivity))

private lemma eventually_crosses (hθ : θ < 1) : ∃ r : ℕ, 3 ≤ r ∧ θ ≤ crossing r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (1 - θ))
  refine ⟨n + 3, by omega, ?_⟩
  have h := (div_lt_iff₀ (sub_pos.mpr hθ)).mp hn
  have he := mul_lt_mul_of_pos_right h (show 0 < (n : ℝ) + 3 by positivity)
  have he' := mul_pos (sub_pos.mpr hθ) (show 0 < (n : ℝ) + 3 by positivity)
  unfold crossing
  push_cast
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [he, he']

/-- Exact intervals of optimality. Adjacent arities are both optimal at a
transition. Arity three has no lower threshold. -/
theorem D_eq_term_iff (hr : 3 ≤ r) :
    D θ = term r θ ↔ (r = 3 ∨ crossing (r - 1) ≤ θ) ∧ θ ≤ crossing r := by
  constructor
  · intro h
    constructor
    · by_cases he : r = 3
      · exact Or.inl he
      right
      have hr' : 3 ≤ r - 1 := by omega
      apply (term_le_succ_iff hr').mp
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r), ← h]
      exact term_le_D θ hr'
    · apply (succ_le_term_iff hr).mp
      rw [← h]
      exact term_le_D θ (by omega)
  · rintro ⟨hl, hu⟩
    refine le_antisymm (D_le_iff.mpr ?_) (term_le_D θ hr)
    intro k hk
    rcases le_total r k with hrk | hkr
    · induction k, hrk using Nat.le_induction with
      | base => exact le_rfl
      | succ k h ih =>
        exact ((succ_le_term_iff (hr.trans h)).mpr
          (hu.trans (crossing_mono hr h))).trans (ih (hr.trans h))
    · have hchain (j : ℕ) (hkj : k ≤ j) (hjr : j ≤ r) : term k θ ≤ term j θ := by
        induction j, hkj using Nat.le_induction with
        | base => exact le_rfl
        | succ j h ih =>
          have hl' : crossing (r - 1) ≤ θ := hl.resolve_left (by omega)
          exact (ih (by omega)).trans ((term_le_succ_iff (hk.trans h)).mpr
            ((crossing_mono (hk.trans h) (by omega)).trans hl'))
      exact hchain r hkr le_rfl

theorem D_attained (hθ : θ < 1) : ∃ r : ℕ, 3 ≤ r ∧ D θ = term r θ := by
  have h := eventually_crosses hθ
  let r := Nat.find h
  obtain ⟨hr, hu⟩ := Nat.find_spec h
  refine ⟨r, hr, (D_eq_term_iff hr).mpr ⟨?_, hu⟩⟩
  by_cases he : r = 3
  · exact Or.inl he
  right
  have hr' : 3 ≤ r - 1 := by change 3 ≤ r at hr; omega
  have hn := Nat.find_min h (show r - 1 < r by omega)
  exact (not_le.mp (fun hle ↦ hn ⟨hr', hle⟩)).le

lemma D_at_crossing (hr : 3 ≤ r) :
    D (crossing r) = 1 / ((r : ℝ) * (r + 1)) := by
  have he : D (crossing r) = term r (crossing r) := by
    refine (D_eq_term_iff hr).mpr ⟨?_, le_rfl⟩
    by_cases h : r = 3
    · exact Or.inl h
    exact Or.inr (crossing_mono (by omega) (by omega))
  rw [he, term, crossing]
  have h : 0 < (r : ℝ) := by linarith [three_cast hr]
  have h' := denom_pos hr
  field_simp
  ring

lemma D_attained_iff : (∃ r : ℕ, 3 ≤ r ∧ D θ = term r θ) ↔ θ < 1 := by
  refine ⟨?_, D_attained⟩
  rintro ⟨r, hr, he⟩
  exact ((D_eq_term_iff hr).mp he).2.trans_lt (crossing_lt_one hr)

/-- For θ below one, pointwise strict budget inequalities also suffice,
because the envelope is attained. -/
lemma D_lt_iff_budget (hθ : θ < 1) : D θ < b ↔
    ∀ r : ℕ, 3 ≤ r → 1 - 1 / (r : ℝ) - ((r : ℝ) - 2) * b < θ := by
  have he (r : ℕ) (hr : 3 ≤ r) : term r θ < b ↔
      1 - 1 / (r : ℝ) - ((r : ℝ) - 2) * b < θ := by
    rw [term, div_lt_iff₀' (denom_pos hr), sub_lt_comm]
  refine ⟨fun h r hr ↦ (he r hr).mp ((term_le_D θ hr).trans_lt h), ?_⟩
  intro h
  obtain ⟨r, hr, hmax⟩ := D_attained hθ
  rw [hmax]
  exact (he r hr).mpr (h r hr)

lemma crossing_three : crossing 3 = 7 / 12 := by norm_num [crossing]

lemma term_three (θ : ℝ) : term 3 θ = 2 / 3 - θ := by
  norm_num [term]

lemma D_eq_three_iff : D θ = 2 / 3 - θ ↔ θ ≤ 7 / 12 := by
  rw [← term_three, D_eq_term_iff (by decide : 3 ≤ 3), crossing_three]
  simp

lemma D_eq_three (hθ : θ ≤ 7 / 12) : D θ = 2 / 3 - θ := D_eq_three_iff.mpr hθ

lemma D_lt_theta (hθ : 1 / 3 < θ) : D θ < θ := by
  have h := antitone_D hθ.le
  rw [D_eq_three (θ := 1 / 3) (by norm_num)] at h
  linarith

lemma chain_le_D_iff : chain θ ≤ D θ ↔ 7 / 15 ≤ θ := by
  unfold chain
  constructor
  · intro h
    by_contra! h'
    rw [D_eq_three (by linarith)] at h
    linarith
  · intro h
    have hl := term_le_D θ (by decide : 3 ≤ 3)
    rw [term_three] at hl
    linarith

lemma D_le_chain_iff : D θ ≤ chain θ ↔ θ ≤ 7 / 15 := by
  unfold chain
  constructor
  · intro h
    have hl := term_le_D θ (by decide : 3 ≤ 3)
    rw [term_three] at hl
    linarith
  · intro h
    rw [D_eq_three (by linarith)]
    linarith

lemma chain_eq_D_iff : chain θ = D θ ↔ θ = 7 / 15 := by
  rw [le_antisymm_iff, chain_le_D_iff, D_le_chain_iff]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

lemma B_le_half (θ : ℝ) : B θ ≤ 1 / 2 := min_le_left _ _

lemma B_nonneg (θ : ℝ) : 0 ≤ B θ :=
  le_min (by norm_num) ((D_nonneg θ).trans (le_max_right _ _))

lemma B_pos (hθ : θ < 1) : 0 < B θ :=
  lt_min (by norm_num) ((D_pos hθ).trans_le (le_max_right _ _))

lemma B_eq_half (hθ : θ ≤ 1 / 3) : B θ = 1 / 2 := by
  unfold B
  exact min_eq_left ((show 1 / 2 ≤ chain θ by unfold chain; linarith).trans (le_max_left _ _))

lemma B_lt_half (hθ : 1 / 3 < θ) : B θ < 1 / 2 := by
  have h := antitone_D hθ.le
  rw [D_eq_three (θ := 1 / 3) (by norm_num)] at h
  exact (min_le_right _ _).trans_lt (max_lt (by unfold chain; linarith) (by linarith))

lemma B_eq_max (hθ : 1 / 3 ≤ θ) : B θ = max (chain θ) (D θ) := by
  have h := antitone_D hθ
  rw [D_eq_three (θ := 1 / 3) (by norm_num)] at h
  exact min_eq_right (max_le (by unfold chain; linarith) (by linarith))

lemma D_le_B (hθ : 1 / 3 ≤ θ) : D θ ≤ B θ := by
  rw [B_eq_max hθ]
  exact le_max_right _ _

lemma chain_le_B (hθ : 1 / 3 ≤ θ) : chain θ ≤ B θ := by
  rw [B_eq_max hθ]
  exact le_max_left _ _

lemma B_eq_chain (h₁ : 1 / 3 ≤ θ) (h₂ : θ ≤ 7 / 15) : B θ = (5 - 9 * θ) / 4 := by
  rw [B_eq_max h₁, max_eq_left (D_le_chain_iff.mpr h₂)]
  rfl

lemma B_eq_D (hθ : 7 / 15 ≤ θ) : B θ = D θ := by
  rw [B_eq_max (by linarith), max_eq_right (chain_le_D_iff.mpr hθ)]

lemma B_eq_three (h₁ : 7 / 15 ≤ θ) (h₂ : θ ≤ 7 / 12) : B θ = 2 / 3 - θ :=
  (B_eq_D h₁).trans (D_eq_three h₂)

/-- The three regions in the statement of the polynomial-scale formula. -/
theorem B_piecewise (θ : ℝ) : B θ =
    if θ ≤ 1 / 3 then 1 / 2
    else if θ < 1 / 2 then max ((5 - 9 * θ) / 4) (D θ) else D θ := by
  split_ifs with h h'
  · exact B_eq_half h
  · exact B_eq_max (le_of_not_ge h)
  · exact B_eq_D (by linarith)

@[simp] lemma B_zero : B 0 = 1 / 2 := B_eq_half (by norm_num)
@[simp] lemma B_third : B (1 / 3) = 1 / 2 := B_eq_half le_rfl
@[simp] lemma B_middle : B (7 / 15) = 1 / 5 := by rw [B_eq_three le_rfl (by norm_num)]; norm_num
@[simp] lemma B_half : B (1 / 2) = 1 / 6 := by rw [B_eq_three (by norm_num) (by norm_num)]; norm_num
@[simp] lemma B_first_crossing : B (7 / 12) = 1 / 12 := by
  rw [B_eq_three (by norm_num) le_rfl]; norm_num
@[simp] lemma B_one : B 1 = 0 := by rw [B_eq_D (by norm_num), D_eq_zero le_rfl]

end
end KiwiLean.P16a
