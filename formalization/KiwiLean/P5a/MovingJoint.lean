module

public import KiwiLean.P5a.MovingUniform
public import KiwiLean.P5a.MovingSplitEvent

/-! # Joint event for frozen variance and split errors

One event works for every admissible dyadic density, every parent depth
in the fine part of the tree and every monotone schedule. The sole extra
geometric requirement on the starting depth is the comparison with the
preceding generation of spatial blocks. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset Filter MeasureTheory Real ClockGrid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n : ℕ} {C : ℝ}

/-- Pathwise inputs to both frozen variance estimates at a fixed
dyadic upper bound on the density. -/
def ClockGrid.VarianceInputs (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ) (n : ℕ)
    (r : ℤ) (d : ℕ) (ρ B : ℝ) : Prop :=
  ∀ m, start (log n) ≤ m+1 → m+1 < d →
    LevelVariance μ Y S n r d (m+1) ρ B ∧ LevelVariance μ Y S n r d (m+2) ρ B ∧
    ∀ z : ℕ → ℤ, Monotone z → ∃ e : ClockNode (m+1) → ℝ,
      (∑ p, e p) ≤ 2 * splitBudget d ρ B ∧ ∀ p, SplitErrors (clock μ Y) S z n r d p (e p)

theorem ClockLaw.variance_inputs (h : ClockLaw X μ) (hn : 2 ≤ n) (hd : 2^d ≤ n)
    (hs : 2 * log n ≤ (2:ℝ)^start (log n))
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 3 * (1/(n:ℝ)^7) ∧ ∀ ω ∉ E, ∀ j ≤ d,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
      VarianceInputs μ (X 0) (walk (sample X ω)) n r d ((2:ℝ)^j) (movingConstant μ X C) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : log n ≤ (2:ℝ)^start (log n) := by linarith only [hs,log_nonneg hn']
  obtain ⟨A,hA,hv⟩ := h.moving_uniform hn hd hl hC hc r
  let P (p : ℕ × ℕ) (ω : Ω) :=
    let j := p.1
    let m := p.2
    start (log n) ≤ m+1 → m+1 < d →
    occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * (2:ℝ)^j →
    ∀ z : ℕ → ℤ, Monotone z → ∃ e : ClockNode (m+1) → ℝ,
      (∑ q, e q) ≤ 2 * splitBudget d ((2:ℝ)^j) (movingConstant μ X C) ∧
      ∀ q, SplitErrors (clock μ (X 0)) (walk (sample X ω)) z n r d q (e q)
  have hsingle (p : ℕ × ℕ) : ∃ E : Set Ω, μ.real E ≤ 2 * (1/(n:ℝ)^10) ∧
      ∀ ω ∉ E, P p ω := by
    obtain ⟨j,m⟩ := p
    by_cases hm : start (log n) ≤ m+1 ∧ m+1 < d
    · have hp := hs.trans (pow_le_pow_right₀ (by norm_num) hm.1)
      rw [pow_succ] at hp
      have hL : log n ≤ (2:ℝ)^m := by linarith only [hp]
      obtain ⟨E,hE,he⟩ := h.split_errors (ρ := (2:ℝ)^j) hn hm.2 hL
        (one_le_pow₀ (by norm_num)) hC hc r
      exact ⟨E,hE,fun ω hω _ _ => he ω hω⟩
    exact ⟨∅,by rw [measureReal_empty]; positivity,fun _ _ h₁ h₂ => False.elim (hm ⟨h₁,h₂⟩)⟩
  choose E hE he using hsingle
  let T := range (d+1) ×ˢ range (d+1)
  have ht : (T.card : ℝ) ≤ (n:ℝ)^3 := by
    have hh : d+1 ≤ n := d.lt_two_pow_self.trans_le hd
    rw [show T.card = (d+1)*(d+1) by simp [T], Nat.cast_mul, ← sq]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hh) 2).trans
      (pow_le_pow_right₀ hn' (by decide : 2 ≤ 3))
  have hB : μ.real (⋃ p ∈ T, E p) ≤ 2 * (1/(n:ℝ)^7) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun p _ => hE p).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
    have hp := zero_lt_one.trans_le hn'
    field_simp
  refine ⟨A ∪ ⋃ p ∈ T, E p,
    (measureReal_union_le _ _).trans ((add_le_add hA hB).trans_eq (by ring)),?_⟩
  intro ω hω j hj hocc m hm hmd
  have hv' := hv ω (fun a => hω (Or.inl a)) j hj hocc
  have hp : (j,m) ∈ T := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  exact ⟨hv' _ hm hmd.le, hv' _ (by omega) hmd,
    he (j,m) ω (fun a => hω (Or.inr (Set.mem_iUnion₂.mpr ⟨(j,m),hp,a⟩))) hm hmd hocc⟩

/-- The precise dyadic regime used in `FineEstimates`. -/
theorem ClockLaw.fine_inputs (h : ClockLaw X μ) (k : ℕ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) :
    ∀ᶠ N : ℕ in atTop,
      let n := (2^N : ℕ)^2
      let d := N+k+1
      let r := -(2^(N+k) : ℤ)
      let M := clockMass μ X
      let H := clockIntervalConstant μ X
      ∃ E : Set Ω, μ.real E ≤ 3 * (1/(n:ℝ)^7) ∧ ∀ ω ∉ E, ∀ j : ℕ,
        (2:ℝ)^j ≤ 2*(2*M + 256*H^2 + 32*H) * (log n)^3 →
        occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) / (2:ℝ)^d ≤ (2:ℝ)^j →
        VarianceInputs μ (X 0) (walk (sample X ω)) n r d ((2:ℝ)^j)
          (movingConstant μ X C) := by
  let A := 2 * (2*clockMass μ X + 256*(clockIntervalConstant μ X)^2 +
    32*clockIntervalConstant μ X)
  have ht : Tendsto (fun N : ℕ => log (↑((2^N)^2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono log_dyadic_lower tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (k+1), eventually_ge_atTop 2,
    ht.eventually_ge_atTop A, ht.eventually (start_large 4 (by norm_num))] with N hk hN ha hs
  let n := (2^N : ℕ)^2
  obtain ⟨hn,hd,_,h₁,_⟩ := dyadic_root_geometry hk
  have h₄ : (log n)^4 ≤ (2:ℝ)^start (log n) := by
    simpa only [Real.rpow_ofNat] using hs
  have h₂ : (2:ℝ) ≤ log n := (show (2:ℝ) ≤ N by exact_mod_cast hN).trans (log_dyadic_lower N)
  have hL : 2 * log n ≤ (2:ℝ)^start (log n) := by
    refine le_trans ?_ ((pow_le_pow_right₀ h₁ (by decide : 2 ≤ 4)).trans h₄)
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₁)
  obtain ⟨E,hE,he⟩ := h.variance_inputs hn hd hL hC hc (-(2^(N+k) : ℤ))
  refine ⟨E,hE,?_⟩
  intro ω hω j hj hocc
  have hj' : j ≤ N+k+1 := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    calc
      (2:ℝ)^j ≤ A * (log n)^3 := hj
      _ ≤ log n * (log n)^3 := mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans h₁) _)
      _ = (log n)^4 := by ring
      _ ≤ (2:ℝ)^start (log n) := h₄
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (dyadic_start hN)
  apply he ω hω j hj'
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hocc

end KiwiLean.P5a
