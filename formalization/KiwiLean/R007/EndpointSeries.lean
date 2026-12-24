import KiwiLean.R007.EndpointIsometry
import Mathlib.Analysis.PSeries
/-! Construction of the actual infinite left comparison as an L² limit
on common iid exponential coordinates, with quantitative mean-square
tail O(k²/n) for a fixed cap k. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

def capRatio (k i:ℕ):ℝ := min 1 ((k:ℝ)/(i:ℝ))

theorem capRatio_energy (k n m:ℕ) (hn:0<n) (hm:n≤m) :
    (∑i∈Ioc n m,(capRatio k i)^2) ≤ (k:ℝ)^2/n := by
  calc
    _ ≤ ∑i∈Ioc n m,(k:ℝ)^2*((i:ℝ)^2)⁻¹ := by
      apply sum_le_sum;intro i _
      have A : 0≤capRatio k i := le_min (by norm_num) (by positivity)
      refine (pow_le_pow_left₀ A (min_le_right _ _) 2).trans_eq ?_
      rw [div_pow,div_eq_mul_inv]
    _ = (k:ℝ)^2 * ∑i∈Ioc n m,((i:ℝ)^2)⁻¹ := by rw [mul_sum]
    _ ≤ (k:ℝ)^2 * ((n:ℝ)⁻¹-(m:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hn.ne' hm) (sq_nonneg _)
    _ ≤ _ := by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)

theorem expBasket_split (k n m:ℕ) (hm:n≤m) (z:RefSpace):
    expBasket (capRatio k) (Ioc 0 m) z-expBasket (capRatio k) (Ioc 0 n) z=
      expBasket (capRatio k) (Ioc n m) z := by
  unfold expBasket
  rw [←Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) hm,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)];ring

theorem ref_tail_square (k n m:ℕ) (hn:0<n) (hm:n≤m) :
    (∫z:RefSpace,(expBasket (capRatio k) (Ioc 0 m) z-expBasket (capRatio k) (Ioc 0 n) z)^2 ∂refLaw)
      ≤ 2*((k:ℝ)^2/n) := by
  simp_rw [expBasket_split k n m hm, expBasketEnergy]
  exact mul_le_mul_of_nonneg_left (capRatio_energy k n m hn hm) (by norm_num)

private theorem norm_sq_toLp {f:RefSpace→ℝ} (hf:MemLp f 2 refLaw):
    ‖hf.toLp f‖^2 = ∫z:RefSpace,(f z)^2 ∂refLaw := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz,pow_two]

def refTrunc (k n:ℕ) : Lp ℝ 2 refLaw :=
  (expBasketLp (capRatio k) (Ioc 0 (n+1))).toLp _

theorem ref_dist (k n m:ℕ) (hn:n≤m) :
    dist (refTrunc k n) (refTrunc k m) ≤ Real.sqrt (2*((k:ℝ)^2/((n:ℝ)+1))) := by
  rw [dist_comm,dist_eq_norm]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  unfold refTrunc
  rw [←MemLp.toLp_sub, norm_sq_toLp]
  simpa only [Pi.sub_apply,Nat.cast_add,Nat.cast_one] using ref_tail_square k (n+1) (m+1) (by omega) (by omega)

theorem ref_series_converges (k:ℕ) : ∃Z:Lp ℝ 2 refLaw, Tendsto (refTrunc k) atTop (𝓝 Z) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun n:ℕ=>Real.sqrt (2*((k:ℝ)^2/((n:ℝ)+1)))) (ref_dist k)
  have D:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n:ℕ=>le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
  have E:Tendsto (fun n:ℕ=>(k:ℝ)^2/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop D
  simpa using (Filter.Tendsto.sqrt ((tendsto_const_nhds (x:=(2:ℝ))).mul E))

#print axioms ref_series_converges
end KiwiLean.R007.BlockFourier
