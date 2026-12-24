import KiwiLean.P5e.SmallBranching
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Joining the sparse time count and the penalized spatial count.
Polynomial multiplicities do not erase a strict exponent gap. -/
namespace KiwiLean.P5e.Branching
open Filter Real
open scoped Topology
variable {a b d A B : ℝ} {k : ℕ}

theorem absorb_polynomial (ha : a < d) (hb : b < d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ c < d, ∀ᶠ n : ℕ in atTop,
      A * exp (a*n) + B * n^k * exp (b*n) ≤ (A+B) * exp (c*n) := by
  let c := (max a b + d)/2
  have hm : max a b < d := max_lt_iff.mpr ⟨ha,hb⟩
  have hac : a < c := (le_max_left a b).trans_lt (by dsimp [c]; linarith)
  have hbc : b < c := (le_max_right a b).trans_lt (by dsimp [c]; linarith)
  refine ⟨c,by dsimp [c]; linarith,?_⟩
  have H := (isLittleO_pow_exp_pos_mul_atTop k (sub_pos.mpr hbc)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H] with n hn
  have hx : (n:ℝ)^k ≤ exp ((c-b)*n) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)^k by positivity),
      abs_of_pos (exp_pos _), one_mul] using hn
  have he : exp (a*n) ≤ exp (c*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hac.le (Nat.cast_nonneg n))
  have hs : (n:ℝ)^k * exp (b*n) ≤ exp (c*n) := by
    refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he hA) (mul_le_mul_of_nonneg_left hs hB)

/-- Counting a union of one exceptional family and the cells charged
to finitely many spatial squares. The statement allows overlapping charges. -/
theorem charged_union {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (cells sparse : Finset ι) (cover : Finset α) (fiber : α → Finset ι)
    (Q : ℝ) (h : cells ⊆ sparse ∪ cover.biUnion fiber)
    (hq : ∀ j ∈ cover, ((fiber j).card:ℝ) ≤ Q) :
    (cells.card:ℝ) ≤ sparse.card + cover.card * Q := by
  have hc : (cells.card:ℝ) ≤ sparse.card + ∑ j ∈ cover, ((fiber j).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card h).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have he := Finset.sum_le_sum hq
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact hc.trans (add_le_add_right he _)

/-- The quantitative joining step for the last time-scale count.
The sparse exponent and the spatial exponent can be different. -/
theorem join_exponents {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (cells sparse : ℕ → Finset ι) (cover : ℕ → Finset α) (fiber : ℕ → α → Finset ι)
    {C : ℝ} (ha : a < d) (hb : b < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, cells n ⊆ sparse n ∪ (cover n).biUnion (fiber n) ∧
      ((sparse n).card:ℝ) ≤ A * exp (a*n) ∧ ((cover n).card:ℝ) ≤ B * exp (b*n) ∧
      ∀ j ∈ cover n, ((fiber n j).card:ℝ) ≤ C * n^k) :
    ∃ c < d, ∀ᶠ n in atTop, ((cells n).card:ℝ) ≤ (A+B*C) * exp (c*n) := by
  obtain ⟨c,hc,he⟩ := absorb_polynomial (k := k) ha hb hA (mul_nonneg hB hC)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,he] with n hn hne
  obtain ⟨hu,hs,hcover,hf⟩ := hn
  refine (charged_union _ _ _ _ _ hu hf).trans ?_
  refine (add_le_add hs (mul_le_mul_of_nonneg_right hcover (by positivity))).trans ?_
  convert hne using 1
  ring

#print axioms absorb_polynomial
#print axioms join_exponents
end KiwiLean.P5e.Branching
