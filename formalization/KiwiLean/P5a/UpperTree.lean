module

public import KiwiLean.P5a.Upper
public import KiwiLean.P5a.UpperPotential

/-! # Deterministic tree argument for the sharp upper bound

At each node the density and correction are divided by the width of
*that node*. Consequently a parent compares with the average of its two
children. The tree is indexed by the successive binary choices, most
recent choice first. -/

@[expose] public section

namespace KiwiLean.P5a
open Finset Real
open scoped BigOperators

abbrev ClockNode (m : ℕ) := Fin m → Bool
abbrev ClockTree := (m : ℕ) → ClockNode m → ℝ

def clockParent {m : ℕ} (p : ClockNode (m + 1)) : ClockNode m := fun i => p i.succ

def clockChild {m : ℕ} (p : ClockNode m) (b : Bool) : ClockNode (m + 1) :=
  Fin.consEquiv (fun _ => Bool) (b, p)

@[simp] theorem clockParent_child {m : ℕ} (p : ClockNode m) (b : Bool) :
    clockParent (clockChild p b) = p := by
  funext i
  simp [clockParent, clockChild, Fin.consEquiv]

noncomputable def childAverage {m : ℕ} (f : ClockNode (m + 1) → ℝ) (p : ClockNode m) : ℝ :=
  (f (clockChild p true) + f (clockChild p false)) / 2

theorem mean_children {m : ℕ} (f : ClockNode (m + 1) → ℝ) :
    (𝔼 p, f p) = 𝔼 q, childAverage f q := by
  let e : Bool × ClockNode m ≃ ClockNode (m + 1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.expect_equiv e (fun i => f (e i)) f (fun _ => rfl),
    expect_eq_sum_div_card, expect_eq_sum_div_card, Fintype.sum_prod_type_right]
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, Fintype.sum_bool, childAverage, clockChild, ← sum_div, e]
  ring

theorem mean_parent {m : ℕ} (f : ClockNode m → ℝ) :
    (𝔼 p : ClockNode (m + 1), f (clockParent p)) = 𝔼 q, f q := by
  rw [mean_children]
  apply expect_congr rfl
  intro i _
  simp only [childAverage, clockParent_child]
  ring

/-- The normalized corrected potential U_m. -/
noncomputable def levelPotential (ρ : ℝ) (D C : ClockTree) (m : ℕ) : ℝ :=
  𝔼 p, (clockPotential ρ (D m p) + clockWeight ρ (D m p) * C m p)

/-- E_m, including the convention of zero loss at the root. -/
noncomputable def levelLoss (ρ : ℝ) (D : ClockTree) : ℕ → ℝ
  | 0 => 0
  | m + 1 => 𝔼 p, clockLoss ρ (D (m + 1) p) (D m (clockParent p))

/-- Left side of (4) divided by the parent's width. -/
noncomputable def treeComparison (D C : ClockTree) (m : ℕ) (p : ClockNode m) : ℝ :=
  childAverage (fun q => D (m + 1) q + C (m + 1) q) p - (D m p + C m p)

/-- Change of the weight multiplying the correction, averaged over the children. -/
noncomputable def weightChange (ρ : ℝ) (D C : ClockTree) (m : ℕ) : ℝ :=
  𝔼 p, (clockWeight ρ (D (m + 1) p) - clockWeight ρ (D m (clockParent p))) *
    C (m + 1) p

variable {D C T : ClockTree} {ρ : ℝ} {m : ℕ}

/-- Accounting identity before the comparison and weight estimates. -/
theorem levelPotential_step (ρ : ℝ) (D C : ClockTree) (m : ℕ) :
    levelPotential ρ D C (m + 1) - levelPotential ρ D C m + levelLoss ρ D (m + 1) =
      (𝔼 p, clockWeight ρ (D m p) * treeComparison D C m p) + weightChange ρ D C m := by
  unfold levelPotential weightChange
  rw [levelLoss, mean_children, mean_children (fun p =>
    clockLoss ρ (D (m + 1) p) (D m (clockParent p))),
    mean_children (fun p => (clockWeight ρ (D (m + 1) p) -
      clockWeight ρ (D m (clockParent p))) * C (m + 1) p),
    ← expect_sub_distrib, ← expect_add_distrib, ← expect_add_distrib]
  apply expect_congr rfl
  intro p _
  simp only [treeComparison, childAverage, clockParent_child, clockLoss]
  ring

theorem levelLoss_bounds (hρ : 0 < ρ)
    (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (m : ℕ) :
    0 ≤ levelLoss ρ D (m + 1) ∧ levelLoss ρ D (m + 1) ≤ 2 * ρ := by
  rw [levelLoss]
  refine ⟨expect_nonneg fun _ _ => clockLoss_nonneg hρ (hD _ _) (hD _ _), ?_⟩
  apply le_trans (expect_le_expect fun _ _ => clockLoss_le hρ (hD _ _) (hD _ _))
  rw [expect_add_distrib, mean_parent]
  linarith only [hm m, hm (m + 1)]

theorem level_imbalance (hρ : 0 < ρ)
    (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ) (m : ℕ) :
    (𝔼 p, (|D (m + 1) p - D m (clockParent p)| / ρ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ)) ≤
      (3 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
      (levelLoss ρ D (m + 1) / ρ ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) := by
  rw [levelLoss]
  apply mean_clock_imbalance univ_nonempty hρ (hD _) (fun _ => hD _ _) (hm _)
  rw [mean_parent]
  exact hm _

theorem levelPotential_bounds (hρ : 0 < ρ) (hD : ∀ p, 0 ≤ D m p) :
    (𝔼 p, D m p) - 2 * (𝔼 p, |C m p|) ≤ levelPotential ρ D C m ∧
    levelPotential ρ D C m ≤ 2 * (𝔼 p, D m p) + 2 * (𝔼 p, |C m p|) := by
  have ha (p : ClockNode m) :
      |clockWeight ρ (D m p) * C m p| ≤ 2 * |C m p| := by
    obtain ⟨h₁, h₂⟩ := clockWeight_bounds hρ (hD p)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ clockWeight ρ (D m p) by linarith)]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  unfold levelPotential
  rw [mul_expect, ← expect_sub_distrib, mul_expect, ← expect_add_distrib]
  constructor
  · refine expect_le_expect fun p _ => ?_
    linarith only [(abs_le.mp (ha p)).1, (clockPotential_bounds hρ (hD p)).1]
  · refine expect_le_expect fun p _ => ?_
    linarith only [(abs_le.mp (ha p)).2, (clockPotential_bounds hρ (hD p)).2]

/-- Equation (4) allows an absolute bounded error per unit parent width.
After averaging, weighting can at most double that error. -/
theorem weighted_comparison {B : ℝ} (hρ : 0 < ρ) (hD : ∀ p, 0 ≤ D m p)
    (herr : ∀ p, |treeComparison D C m p - T m p| ≤ B) :
    (𝔼 p, clockWeight ρ (D m p) * treeComparison D C m p) ≤
      (𝔼 p, clockWeight ρ (D m p) * T m p) + 2 * B := by
  rw [← sub_le_iff_le_add', ← expect_sub_distrib]
  apply le_trans _ (Fintype.expect_const (ι := ClockNode m) (2 * B)).le
  refine expect_le_expect fun p _ => ?_
  rw [← mul_sub]
  obtain ⟨h₁, h₂⟩ := clockWeight_bounds hρ (hD p)
  exact (le_abs_self _).trans (by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ clockWeight ρ (D m p) by linarith)]
    exact mul_le_mul h₂ (herr p) (abs_nonneg _) (by norm_num))

/-- Derive (14) from the comparison policy bound, the coefficient change
estimate, and the local approximation (4). -/
theorem level_increment {B K : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ)
    (herr : ∀ p, |treeComparison D C m p - T m p| ≤ B)
    (hcomp : (𝔼 p, clockWeight ρ (D m p) * T m p) ≤
      B * K * √(codingFactor K (levelLoss ρ D) m))
    (hw : weightChange ρ D C m ≤ levelLoss ρ D (m + 1) / 2 + B * K) :
    levelPotential ρ D C (m + 1) - levelPotential ρ D C m + levelLoss ρ D (m + 1) / 2 ≤
      4 * B * K * √(codingFactor K (levelLoss ρ D) m) := by
  have hK₀ : 0 ≤ K := le_trans zero_le_one hK
  have h₁ : 1 ≤ √(codingFactor K (levelLoss ρ D) m) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg
      (lossHistory_nonneg fun i _ => (levelLoss_bounds hρ hD hm i).1) hK₀))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB hK₀)
  have h₃ := mul_le_mul_of_nonneg_left hK hB
  linarith only [levelPotential_step ρ D C m, weighted_comparison hρ (hD m) herr,
    hcomp, hw, h₂, h₃]

/-- The deterministic tree bound. The estimates still required from the
walk are the total mass and correction bounds at the endpoints, (4), and
the two weighted estimates for the predictable policies at fine levels. -/
theorem upper_of_tree {s t : ℕ} {B d L : ℝ}
    (hρ : 1 ≤ ρ) (hB : 0 ≤ B) (hd : 0 ≤ d) (hL : 0 ≤ L) (hst : s ≤ t)
    (hlevels : ((t - s : ℕ) : ℝ) ≤ d * L)
    (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ)
    (hstart : (𝔼 p, D s p) ≤ ρ / 32) (hend : ρ / 2 ≤ 𝔼 p, D t p)
    (hCs : (𝔼 p, |C s p|) ≤ ρ / 32) (hCt : (𝔼 p, |C t p|) ≤ ρ / 32)
    (herr : ∀ m ∈ Ico s t, ∀ p, |treeComparison D C m p - T m p| ≤ B)
    (hcomp : ∀ m ∈ Ico s t, (𝔼 p, clockWeight ρ (D m p) * T m p) ≤
      B * ρ ^ (1 / 3 : ℝ) * √(codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m))
    (hw : ∀ m ∈ Ico s t, weightChange ρ D C m ≤
      levelLoss ρ D (m + 1) / 2 + B * ρ ^ (1 / 3 : ℝ)) :
    ρ ≤ (8 * (128 * (4 * B) ^ 2 + 1) * d) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  apply upper_of_comparisons (E := levelLoss ρ D) (U := levelPotential ρ D C)
    hρ₀ hd hL hst hlevels (fun i _ => (levelLoss_bounds hρ₀ hD hm i).1)
  · intro i _
    linarith only [(levelLoss_bounds hρ₀ hD hm i).2, hρ₀]
  · linarith only [(levelPotential_bounds (C := C) hρ₀ (hD s)).2, hstart, hCs]
  · linarith only [(levelPotential_bounds (C := C) hρ₀ (hD t)).1, hend, hCt, hρ₀]
  · exact fun i hi => level_increment hρ₀ (Real.one_le_rpow hρ (by norm_num)) hB hD hm
      (herr i hi) (hcomp i hi) (hw i hi)

private theorem fraction_mul_le_mean {ι : Type*} [Fintype ι] {S : Finset ι}
    {f : ι → ℝ} {u : ℝ} (hf : ∀ i, 0 ≤ f i) (hu : ∀ i ∈ S, u ≤ f i) :
    (S.card : ℝ) / Fintype.card ι * u ≤ 𝔼 i, f i := by
  rw [expect_eq_sum_div_card, card_univ, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum S f u hu).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i))

private theorem imbalance_group_term {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ 1 + v) :
    u ^ (2 / 3 : ℝ) ≤ 2 + 2 * v ^ (2 / 3 : ℝ) := by
  have h₂ : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  rcases le_total v 1 with h₁ | h₁
  · have ha := Real.rpow_le_rpow hu (show u ≤ 2 by linarith) (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    linarith only [ha, h₂, Real.rpow_nonneg hv (2 / 3)]
  · have ha := Real.rpow_le_rpow hu (show u ≤ 2 * v by linarith)
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [Real.mul_rpow (by norm_num) hv] at ha
    linarith only [ha, mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hv (2 / 3))]

/-- Group-size estimate (11). Membership in S only needs to imply the
lower threshold on *one* child, allowing arbitrary truncations of the group. -/
theorem imbalance_group_size (hρ : 0 < ρ)
    (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ)
    {S : Finset (ClockNode m)} {u : ℝ} (hu : 0 < u)
    (hS : ∀ p ∈ S, ∃ b, u ≤ 1 +
      |D (m + 1) (clockChild p b) - D m p| / ρ ^ (2 / 3 : ℝ)) :
    (S.card : ℝ) / Fintype.card (ClockNode m) ≤
      (2 + 4 * ((3 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ))) *
      (codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m) ^ (1 / 3 : ℝ) *
      u ^ (-2 / 3 : ℝ) := by
  let f (p : ClockNode (m + 1)) :=
    (|D (m + 1) p - D m (clockParent p)| / ρ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ)
  have hf (p) : 0 ≤ f p := by unfold f; positivity
  have hf' (p) : 0 ≤ childAverage f p := by
    unfold childAverage
    exact div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
  have hg (p) : 0 ≤ 2 + 4 * childAverage f p :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (hf' _))
  have h₁ : (S.card : ℝ) / Fintype.card (ClockNode m) * u ^ (2 / 3 : ℝ) ≤
      2 + 4 * (𝔼 p, f p) := by
    have hs (p) (hp : p ∈ S) : u ^ (2 / 3 : ℝ) ≤ 2 + 4 * childAverage f p := by
      obtain ⟨b,hb⟩ := hS p hp
      have h : u ^ (2 / 3 : ℝ) ≤ 2 + 2 * f (clockChild p b) := by
        unfold f
        rw [clockParent_child]
        exact imbalance_group_term hu.le (by positivity) hb
      unfold childAverage
      cases b <;> linarith only [h, hf (clockChild p true), hf (clockChild p false)]
    have h := fraction_mul_le_mean hg hs
    rwa [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← mean_children] at h
  let K := ρ ^ (1 / 3 : ℝ)
  let E := levelLoss ρ D
  let A := codingFactor K E m
  have hK : 0 < K := by unfold K; positivity
  have hE : 0 ≤ E (m + 1) := (levelLoss_bounds hρ hD hm m).1
  have hW : 0 ≤ lossHistory E m :=
    lossHistory_nonneg fun i _ => (levelLoss_bounds hρ hD hm i).1
  have hW' : E (m + 1) ≤ lossHistory E (m + 1) := by
    rw [lossHistory_succ]
    exact le_add_of_nonneg_left (mul_nonneg (sqrt_nonneg _) hW)
  have ha : 1 + E (m + 1) / K ≤ A :=
    add_le_add_right (div_le_div_of_nonneg_right hW' hK.le) _
  have ha₁ : 1 ≤ A := (le_add_of_nonneg_right (div_nonneg hE hK.le)).trans ha
  have ha₂ : E (m + 1) / K ≤ A := (le_add_of_nonneg_left zero_le_one).trans ha
  have h₂ := (level_imbalance hρ hD hm m).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hE hK.le) ha₂ (show (0 : ℝ) ≤ 1 / 3 by norm_num))
    (by positivity))
  rw [neg_div, Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  unfold f at h₁
  unfold A K E at h₂ ha₁
  linarith only [h₁, h₂, Real.one_le_rpow ha₁ (show (0 : ℝ) ≤ 1 / 3 by norm_num)]

end KiwiLean.P5a
