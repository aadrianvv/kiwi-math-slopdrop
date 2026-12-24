module

public import KiwiLean.P5a.SparseCoarse
public import KiwiLean.P5a.SparseSkipEvent
public import KiwiLean.P5a.MovingSplitEvent

/-! # Summing the realized charges for both packet encoders

The coarse bound uses only total clock mass; the fine bound uses one
ordered comparison of parent and child clocks and one sliding-window
comparison. These are simultaneous in the choice of cut spacing. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid

set_option maxHeartbeats 1000000

variable {m d n j : ℕ} {r : ℤ} {c M L A B ρ : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

def ScanInputs (K : ℝ → ℝ) (U : ℕ → ℝ) (n : ℕ) (r : ℤ) (d : ℕ)
    (L ρ A B : ℝ) : Prop :=
  ∀ j : ℕ, j+1 ≤ d → L^4 ≤ (2:ℝ)^(j+1) →
    3 ≤ j+1 ∧ LevelErrors K U n r d j (splitBudget d ρ A) ∧
      SlotBound K U n r d (j+1) (skipBudget d ρ B)

private theorem fine_rad {q : ℝ} (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (hq : 0 ≤ q) (hq' : q ≤ 96) :
    √(q*ρ*log (2*ρ)) + q*log (2*ρ) ≤ 192 * (√ρ * log (2*ρ)^4) := by
  have hr := zero_le_one.trans hρ
  have hs : 1 ≤ √ρ := by simpa using sqrt_le_sqrt hρ
  have ht := le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)
  have h₁ : √q ≤ 96 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h₂ : √(log (2*ρ)) ≤ log (2*ρ) := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  rw [sqrt_mul (mul_nonneg hq hr),sqrt_mul hq]
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg ρ)) (h₂.trans ht)
    (sqrt_nonneg _) (by positivity)
  have h₄ := mul_le_mul hq' (ht.trans (le_mul_of_one_le_left (by positivity) hs))
    (zero_le_one.trans hl) (by norm_num)
  linarith only [h₃,h₄]

private theorem grouped_fine (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c/2)
    (hS : S.Nonempty) (hd : m ≤ d) (hz : IsSchedule r (2^d) z)
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ScanInputs K U n r d L ρ A B)
    (hj : j+1 ≤ d) (hj' : L^4 ≤ (2:ℝ)^(j+1)) :
    grouped S r d (charge K U S r d c z n) (j+1) ≤
      192*(A+B) * (2:ℝ)^(j+1) * (√ρ * log (2*ρ)^4) := by
  obtain ⟨h₀,h₁,h₂⟩ := he j hj hj'
  rw [grouped_charge]
  refine (add_le_add (grouped_keep hz.1 hj h₁ S) (grouped_skip hK hc hC hS hd h₀ hz h₂)).trans ?_
  rw [← add_div,div_le_iff₀ (Nat.cast_pos.mpr (width_pos _ _))]
  have hh : (2:ℝ)^(j+1) * width d (j+1) = (2:ℝ)^d := by exact_mod_cast width_mul hj
  unfold splitBudget skipBudget
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (fine_rad hρ hl (by norm_num : (0:ℝ) ≤ 2) (by norm_num))
      (by positivity : 0 ≤ A * (2:ℝ)^d))
    (mul_le_mul_of_nonneg_left (fine_rad hρ hl (by norm_num : (0:ℝ) ≤ 96) le_rfl)
      (by positivity : 0 ≤ B * (2:ℝ)^d))).trans_eq ?_
  rw [← hh]
  ring

noncomputable def chargeConstant (M A B : ℝ) : ℝ := 6*(4*M + 192*(A+B))

theorem chargeConstant_nonneg (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ chargeConstant M A B := by unfold chargeConstant; positivity

theorem charge_of_inputs (hK : ∀ x, 0 ≤ K x) (hM : 0 ≤ M)
    (hMass : ∀ x : ℝ, ∀ T : Finset ℤ, (∑ i ∈ T, K (x-i)) ≤ M)
    (hc : 0 < c) (hC : ∀ x, K x ≤ c/2) (hS : S.Nonempty)
    (hd : m ≤ d) (hn : n ≤ (2^d)^2) (hz : IsSchedule r (2^d) z)
    (hL : 2 ≤ L) (hm : L^12 ≤ (2:ℝ)^m)
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ))
    (he : ScanInputs K U n r d L ρ A B) :
    ChargeBound K U S r d c z n ρ (chargeConstant M A B) := by
  let C := 4*M + 192*(A+B)
  let F := grouped S r d (charge K U S r d c z n)
  have h₀ : 0 ≤ C := by unfold C; positivity
  have hR : 1 ≤ ρ^(2/3:ℝ) := one_le_rpow hρ (by norm_num)
  have h₁ : 0 ≤ L := by linarith
  have hfine (j) (_ : j ≤ m+1) (hj : L^4 ≤ (2:ℝ)^j) :
      F j ≤ C * (2:ℝ)^j * ρ^(2/3:ℝ) := by
    by_cases h : j ≤ m
    · cases j with
      | zero =>
        have hh := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 4).trans hj
        norm_num at hh
      | succ j =>
        refine (grouped_fine hK hc hC hS hd hz hρ hl hA hB he (h.trans hd) hj).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
          hbase (by positivity) (by positivity)
    · have hnil : layerIds S r d j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi',he'⟩ := mem_filter.mp hi
        have h' := node_depth (mem_leaves.mp (label_mem (mem_range.mp hi'))).1
        exact h (he' ▸ h')
      rw [show F j = 0 by simp [F,grouped,hnil]]
      positivity
  have hcoarse (j) (_ : j ≤ m+1) (hj : (2:ℝ)^j < L^4) :
      F j ≤ C * (2:ℝ)^j * L^8 := by
    refine (grouped_coarse hK hM hMass hd hn j).trans ?_
    rw [show ((2:ℝ)^j)^3 = (2:ℝ)^j * ((2:ℝ)^j)^2 by ring, ← mul_assoc]
    have hpow : ((2:ℝ)^j)^2 ≤ L^8 :=
      (pow_le_pow_left₀ (by positivity) hj.le 2).trans_eq (by ring)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
      hpow (by positivity) (by positivity)
  unfold ChargeBound
  rw [← grouped_total S r d _ (Nat.le_succ m)]
  refine (ScanBudget.sum_split (by positivity) (by positivity) (by positivity) h₀
    hfine hcoarse).trans ?_
  have hh := mul_le_mul_of_nonneg_left (hm.trans
    (le_mul_of_one_le_right (by positivity) hR)) (by positivity : 0 ≤ 2*C)
  change _ ≤ 6*C * (2:ℝ)^m * ρ^(2/3:ℝ)
  linarith only [hh]

end KiwiLean.P5a.SparseReplay
