import KiwiLean.R007.TentScales

/-! # A four-cut contrast supported on one scale -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

def tentW (j i : ℕ) :=
  (cutW (2*4^j) i + cutW (3*4^j) i - cutW (4^j) i - cutW (4*4^j) i) / 2^j

theorem tent_left {j i : ℕ} (h : i < 4^j) : tentW j i = 0 := by
  have he (k : ℕ) (hk : i < k) : cutW k i = 1 :=
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hk))
  rw [tentW,he _ (by omega),he _ (by omega),he _ h,he _ (by omega)]
  ring

theorem tent_right {j i : ℕ} (h : 4^(j+1) ≤ i) : tentW j i = 0 := by
  rw [pow_succ] at h
  have he (k : ℕ) (hk : k ≤ i+1) : cutW k i = k/((i:ℝ)+1) :=
    min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))
  rw [tentW,he _ (by omega),he _ (by omega),he _ (by omega),he _ (by omega)]
  push_cast
  ring

def center (j : ℕ) (a : Fin (4^j)) := 2*4^j + a.val

theorem center_bounds (j : ℕ) (a : Fin (4^j)) :
    4^j ≤ center j a ∧ center j a < 4^(j+1) := by
  unfold center
  rw [pow_succ]
  omega

theorem tent_center (j : ℕ) (a : Fin (4^j)) :
    1 ≤ 3*(2:ℝ)^j * tentW j (center j a) := by
  let i := center j a
  have hs (k : ℕ) (hk : i < k) : cutW k i = 1 :=
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hk))
  have hl (k : ℕ) (hk : k ≤ i+1) : cutW k i = k/((i:ℝ)+1) :=
    min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))
  have hi : 2*4^j ≤ i ∧ i < 3*4^j := by unfold i center; omega
  change _ ≤ _ * tentW j i
  rw [tentW,hl _ (by omega),hs _ (by omega),hl _ (by omega),hs _ (by omega)]
  have he : (i:ℝ)+1 ≤ 3*4^j := by exact_mod_cast hi.2
  push_cast
  field_simp
  linarith

def peak (g : ℕ → ℝ) (j : ℕ) :=
  (g (2*4^j) + g (3*4^j) - g (4^j) - g (4*4^j)) / 2^j
def level (g : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ range m, (g (4^j) + g (2*4^j) + g (3*4^j) + g (4*4^j)) / 2^j

theorem peak_shuffle {n : ℕ} (u : atArea n) (b : Bits n.sqrt) (j : ℕ) :
    peak (gap (shuffle b u)) j = linear u b (tentW j) := by
  simp only [peak,gap_shuffle,linear_as_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  unfold tentW
  ring

theorem level_shuffle {n : ℕ} (u : atArea n) (b : Bits n.sqrt) (m : ℕ) (a : ℝ) :
    a * level (gap (shuffle b u)) m = linear u b (fun i => a*totalW m i) := by
  simp only [level,gap_shuffle,linear_as_sum,← sum_add_distrib,sum_div]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [totalW,mul_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem level_majorizes (g f : ℕ → ℝ) (m : ℕ) (h : ∀ i ≤ 4^m, f i ≤ g i) :
    (∑ j ∈ range m, |peak g j - peak f j|) ≤ level g m - level f m := by
  unfold level
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have hh : 4*4^j ≤ 4^m := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (mem_range.mp hj)
  rw [peak,peak,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j),← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := h (4^j) (by omega)
  have h2 := h (2*4^j) (by omega)
  have h3 := h (3*4^j) (by omega)
  have h4 := h (4*4^j) hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem level_mgf {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (m : ℕ) {a : ℝ} (ha : |a| ≤ 1/16) :
    (∑ u : atArea n, exp (a * level (gap u) m)) ≤
      C * partCount n * exp (2048*momentCost*a^2*m) := by
  have h1 (i : ℕ) : |a * totalW m i| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul ha (totalW_max m i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply (linear_mgf hc h _ _ h1 (fun u b => level_shuffle u b m a)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (partCount_pos _)).le
  rw [exp_le_exp]
  simp only [mul_pow,← mul_sum]
  have hp := momentCost_nonneg
  linear_combination momentCost*a^2 * totalW_sq m n.sqrt

#print axioms level_mgf
#print axioms level_majorizes
end KiwiLean.R007.Switch.Pressure
