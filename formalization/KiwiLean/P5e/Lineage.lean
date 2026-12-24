import KiwiLean.P5e.Outside
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Simultaneous control of failures along every lineage. The finite
bad-event bound uses outer probability at each recurrence. -/
namespace KiwiLean.P5e.Split
open MeasureTheory Filter Finset
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [IsProbabilityMeasure μ] {q : ℕ}
  {child : Fin q → α → α} {other : Fin q → α → β}
  (D : ∀ i, Split μ (child i) (other i)) (S : Set α)

def many : ℕ → ℕ → Set α
  | 0, k => if k = 0 then Set.univ else ∅
  | n+1, k => ⋃ i, (child i ⁻¹' many n k) ∪
      ((D i).outside S ∩ child i ⁻¹' many n (k-1))

theorem many_bound (n k : ℕ) :
    μ.real (many D S n k) ≤ (2*(q:ℝ))^n * (μ.real S)^k := by
  have hp : 0 ≤ μ.real S := measureReal_nonneg
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0
    · simp [many,hk]
    · simp only [many,ite_eq_right hk,measureReal_empty]
      positivity
  | succ n ih =>
    rw [many]
    have he : μ.real S * μ.real S ^ (k-1) ≤ μ.real S ^ k := by
      cases k
      · simp
      · simp [pow_succ']
    refine (measureReal_iUnion_fintype_le _).trans (le_trans
      (b := ∑ _i : Fin q, 2*((2*(q:ℝ))^n * (μ.real S)^k)) ?_ ?_)
    · refine sum_le_sum fun i _ ↦ (measureReal_union_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add (((D i).child_le _).trans (ih k)) ?_
      refine ((D i).outside_child _ _).trans ((mul_le_mul_of_nonneg_left (ih _) hp).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
      exact le_of_eq (by ring)

def failures (u : ℕ → Fin q) (x : α) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    @ite ℕ (x ∈ (D (u 0)).outside S) (Classical.propDecidable _) 1 0 +
      failures (fun j ↦ u (j+1)) (child (u 0) x) n

omit [IsProbabilityMeasure μ] in
theorem mem_many (u : ℕ → Fin q) (x : α) {n k : ℕ}
    (h : k ≤ failures D S u x n) : x ∈ many D S n k := by
  induction n generalizing u x k with
  | zero =>
    rw [failures] at h
    simp [many,Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    rw [many]
    refine Set.mem_iUnion.mpr ⟨u 0,?_⟩
    rw [failures] at h
    split at h
    next hx => exact Or.inr ⟨hx,ih (fun j ↦ u (j+1)) (child (u 0) x) (by omega)⟩
    · exact Or.inl (ih (fun j ↦ u (j+1)) (child (u 0) x) (by omega))

theorem sparse_failures (hq : 0 < q)
    (hs : μ.real S ≤ (1/(4*(q:ℝ)))^20) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ u : ℕ → Fin q, failures D S u x n ≤ n/20 := by
  let U (n : ℕ) := many D S n (n/20+1)
  have he (n : ℕ) : μ.real (U n) ≤ (1/2:ℝ)^n := by
    refine (many_bound D S _ _).trans ?_
    have h₁ := pow_le_pow_left₀ measureReal_nonneg hs (n/20+1)
    rw [← pow_mul] at h₁
    have hu : 1/(4*(q:ℝ)) ≤ 1 := div_le_one_of_le₀
      (by linarith only [show (1:ℝ) ≤ q by exact_mod_cast hq]) (by positivity)
    have h₂ := pow_le_pow_of_le_one (by positivity) hu (show n ≤ 20*(n/20+1) by omega)
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity : 0 ≤ (2*(q:ℝ))^n)).trans_eq ?_
    rw [← mul_pow,show 2*(q:ℝ)*(1/(4*(q:ℝ))) = 1/2 by field_simp; norm_num]
  have hsum : (∑' n, μ (U n)) ≠ ⊤ := by
    have hh := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hu (n : ℕ) : μ (U n) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
      have hw := ENNReal.ofReal_le_ofReal (he n)
      rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hw
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hu)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hh]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  intro u
  by_contra! h
  exact hn (mem_many D S u x (Nat.succ_le_of_lt h))

#print axioms sparse_failures
end
end KiwiLean.P5e.Split