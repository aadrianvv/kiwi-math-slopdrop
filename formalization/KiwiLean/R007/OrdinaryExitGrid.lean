import KiwiLean.R007.ExitStencilCensus

/-! A finite phase-independent exit grid. Rounding each point upward
gives genuine integer cuts. Every late integer has a grid predecessor
within one mesh width, including the first admissible integer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

def ordinaryExitPoint (a : ℝ) {p : ℕ} (i : Fin (p+1)) : ℝ :=
  max a ((i.val : ℝ) / p)

def ordinaryExitRank (a : ℝ) {p : ℕ} (i : Fin (p+1)) (m : ℕ) : ℕ :=
  ⌈ordinaryExitPoint a i * ((m : ℝ)+1)⌉₊

def ordinaryLateRanks (a : ℝ) (m : ℕ) : Finset ℕ :=
  Finset.Icc ⌈a * ((m : ℝ)+1)⌉₊ (m+1)

theorem ordinary_late_rank_iff {a : ℝ} {m k : ℕ} :
    k ∈ ordinaryLateRanks a m ↔ a * ((m : ℝ)+1) ≤ k ∧ k ≤ m+1 := by
  rw [ordinaryLateRanks,Finset.mem_Icc,Nat.ceil_le]

theorem ordinary_exit_rank_mem {a : ℝ} (au : a ≤ 1) {p : ℕ} (pp : 0 < p)
    (i : Fin (p+1)) (m : ℕ) : ordinaryExitRank a i m ∈ ordinaryLateRanks a m := by
  have ip : (i.val : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have up : ordinaryExitPoint a i ≤ 1 :=
    max_le au ((div_le_one (by exact_mod_cast pp : 0 < (p : ℝ))).mpr ip)
  rw [ordinary_late_rank_iff,ordinaryExitRank]
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (Nat.le_ceil _),
    Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_succ]
  exact mul_le_of_le_one_left (by positivity) up

theorem ordinary_exit_rank_limit {a : ℝ} (ap : 0 < a) {p : ℕ} (i : Fin (p+1))
    {m : ℕ → ℕ} (ml : Tendsto m atTop atTop) :
    Tendsto (fun n => (ordinaryExitRank a i (m n) : ℝ) / ((m n : ℝ)+1))
      atTop (𝓝 (ordinaryExitPoint a i)) := by
  have step : Tendsto (fun n => 1 / ((m n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ml
  let x := ordinaryExitPoint a i
  have xp : 0 < x := ap.trans_le (le_max_left _ _)
  have up : Tendsto (fun n => x + 1 / ((m n : ℝ)+1)) atTop (𝓝 x) := by
    simpa only [add_zero] using step.const_add x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
  · intro n
    exact (le_div_iff₀ (by positivity : 0 < (m n : ℝ)+1)).mpr (Nat.le_ceil _)
  · intro n
    have d : 0 < (m n : ℝ)+1 := by positivity
    apply (div_le_iff₀ d).mpr
    rw [add_mul,one_div_mul_cancel d.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg xp.le d.le)).le

theorem ordinary_exit_grid_predecessor {a : ℝ} {p : ℕ} (pp : 0 < p) {m k : ℕ}
    (hk : k ∈ ordinaryLateRanks a m) :
    ∃ i : Fin (p+1), ordinaryExitRank a i m ≤ k ∧
      ((k - ordinaryExitRank a i m : ℕ) : ℝ) / ((m : ℝ)+1) ≤ 1 / (p : ℝ) := by
  obtain ⟨lo,hi⟩ := ordinary_late_rank_iff.mp hk
  let N := (m : ℝ)+1
  let x := (k : ℝ)/N
  have np : 0 < N := by unfold N; positivity
  have pr : 0 < (p : ℝ) := by exact_mod_cast pp
  have xp : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) np.le
  have x1 : x ≤ 1 := (div_le_one np).mpr (by unfold N; exact_mod_cast hi)
  have fl : (⌊x * p⌋₊ : ℝ) ≤ x * p := Nat.floor_le (mul_nonneg xp pr.le)
  have small : (⌊x * p⌋₊ : ℝ) ≤ p := fl.trans (mul_le_of_le_one_left pr.le x1)
  let i : Fin (p+1) := ⟨⌊x * p⌋₊,Nat.lt_succ_iff.mpr (by exact_mod_cast small)⟩
  have less : ordinaryExitPoint a i ≤ x := max_le ((le_div_iff₀ np).mpr lo)
    ((div_le_iff₀ pr).mpr fl)
  have kl : ordinaryExitRank a i m ≤ k := Nat.ceil_le.mpr ((le_div_iff₀ np).mp less)
  have close : x ≤ (i.val : ℝ)/p + 1/(p : ℝ) := by
    rw [← add_div]
    exact (le_div_iff₀ pr).mpr (Nat.lt_floor_add_one (x*p)).le
  have ceil : (i.val : ℝ)/p ≤ (ordinaryExitRank a i m : ℝ) / N :=
    (le_max_right _ _).trans ((le_div_iff₀ np).mpr (Nat.le_ceil _))
  refine ⟨i,kl,?_⟩
  rw [Nat.cast_sub kl,sub_div]
  change x - (ordinaryExitRank a i m : ℝ)/N ≤ 1/(p : ℝ)
  linarith only [close,ceil]

#print axioms ordinary_exit_rank_limit
#print axioms ordinary_exit_grid_predecessor
end KiwiLean.R007.Gaussian
