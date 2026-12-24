module

public import KiwiLean.P16a.TiltedMeanBasic
public import Mathlib.NumberTheory.Chebyshev

/-! A logarithmic unit interval above half the typical logarithm contributes
O(1/μ) to the sum of prime reciprocals. Group the primes by their distance
from μ to sum the localized weights as a geometric series. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real Finset

private theorem unit_bin {μ z : ℝ} (hm : 0 < μ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ μ/2 ≤ log p ∧ z ≤ log p ∧ log p ≤ z+1) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 18 / μ := by
  have hsub : S ⊆ (Ioc 0 ⌊exp (z+1)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨h,_,_,h'⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor
      ((log_le_iff_le_exp (Nat.cast_pos.mpr h.pos)).mp h')⟩,h⟩
  apply le_of_mul_le_mul_left _ (show 0 < μ/2 * exp z by positivity)
  calc
    _ ≤ ∑ p ∈ S, log p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,h',hz,_⟩ := hs p hp
      have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr h.pos
      rw [← div_eq_mul_inv,div_le_iff₀ hp']
      exact mul_le_mul h' ((le_log_iff_exp_le hp').mp hz) (exp_pos z).le
        (by linarith)
    _ ≤ Chebyshev.theta (exp (z+1)) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    _ ≤ log 4 * exp (z+1) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 3 * (exp z * 3) := by
      rw [exp_add]
      exact mul_le_mul (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
        (mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos z).le)
        (by positivity) (by norm_num)
    _ = _ := by field_simp; ring

private theorem distance_bin {μ : ℝ} (hm : 0 < μ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ μ/2 ≤ log p) (k : ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ => ⌊|log p-μ|⌋₊ = k), (p:ℝ)⁻¹ ≤ 36 / μ := by
  let T := S.filter fun (p : ℕ) => ⌊|log p-μ|⌋₊ = k
  have ht (p : ℕ) (hp : p ∈ T) :
      Nat.Prime p ∧ μ/2 ≤ log p ∧ (k:ℝ) ≤ |log p-μ| ∧ |log p-μ| < (k:ℝ)+1 := by
    obtain ⟨hp₁,rfl⟩ := mem_filter.mp hp
    exact ⟨(hs p hp₁).1,(hs p hp₁).2,Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  rw [← sum_filter_add_sum_filter_not T (fun p : ℕ => μ ≤ log p)]
  refine (add_le_add (unit_bin (z := μ+k) hm _ ?_) (unit_bin (z := μ-k-1) hm _ ?_)).trans
    (by ring_nf; exact le_rfl)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨h,h',ha⟩ := ht p hp
    rw [abs_of_nonneg (sub_nonneg.mpr hp')] at ha
    exact ⟨h,h',by linarith,by linarith⟩
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨h,h',ha⟩ := ht p hp
    rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp hp').le)] at ha
    exact ⟨h,h',by linarith,by linarith⟩

private theorem decay_sum {r : ℝ} (hr : 1 ≤ r) (S : Finset ℕ) :
    ∑ k ∈ S, exp (-(1/(16*r))) ^ k ≤ 17*r := by
  have hr' : 0 < r := by linarith
  let c := 1/(16*r)
  have hc : 0 < c := by unfold c; positivity
  have he : exp (-c) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_lt_one (exp_pos _).le he
  refine (hg.summable.sum_le_tsum S (fun _ _ => by positivity)).trans (hg.tsum_eq.le.trans ?_)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-exp (-c))]
  have hh : exp (-c) ≤ (c+1)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (add_one_le_exp c)
  have hx : 1 ≤ (1-(c+1)⁻¹)*(17*r) := by
    unfold c
    field_simp
    linarith
  rw [mul_comm (17*r)]
  exact hx.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1) (by positivity : 0 ≤ 17*r))

theorem localized_sum {μ r : ℝ} (hm : 0 < μ) (hr : 1 ≤ r) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ μ/2 ≤ log p) :
    ∑ p ∈ S, exp (-(|log p-μ|/(16*r))) * (p:ℝ)⁻¹ ≤ 17*r*(36/μ) := by
  let k := fun p : ℕ => ⌊|log p-μ|⌋₊
  let I := S.image k
  have hi (p) (hp : p ∈ S) : k p ∈ I := mem_image_of_mem k hp
  rw [← sum_fiberwise_of_maps_to hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (decay_sum hr I) (by positivity : 0 ≤ 36/μ))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distance_bin hm S hs j)
    (by positivity : 0 ≤ exp (-(1/(16*r))) ^ j))
  rw [mul_sum]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [← exp_nat_mul,exp_le_exp,show (j:ℝ)* -(1/(16*r)) = -(j/(16*r)) by ring]
  apply neg_le_neg
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [← (mem_filter.mp hp).2]
  exact Nat.floor_le (abs_nonneg _)

end KiwiLean.P16a.Tilted
