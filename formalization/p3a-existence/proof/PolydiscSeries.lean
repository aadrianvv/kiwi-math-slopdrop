import ValuationPowerSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_geometric_product_summable {σ : Type*} [Fintype σ] (r : σ→ℝ)
    (h0 : ∀ i,0≤r i) (h1 : ∀ i,r i<1) :
    Summable (fun v : σ→ℕ => ∏ i,r i ^ v i) := by
  classical
  have hn (v : σ→ℕ) : 0≤∏ i,r i^v i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _
  refine summable_of_sum_le (c:=∏ i, ∑' n : ℕ, r i^n) hn ?_
  intro T
  let S := T.biUnion (fun v => Finset.univ.image v)
  have he : T ⊆ Fintype.piFinset (fun _ : σ => S) := by
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg he (fun v _ _ => hn v)).trans ?_
  rw [Finset.sum_prod_piFinset]
  apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => pow_nonneg (h0 i) _)
  intro i _
  exact (summable_geometric_of_lt_one (h0 i) (h1 i)).sum_le_tsum S
    (fun n _ => pow_nonneg (h0 i) n)

/-- The coefficient series with bounded coefficients is absolutely
summable at every point of the open complex unit polydisc. -/
theorem bounded_MvSeries_polydisc_summable {σ : Type*} [Fintype σ]
    (F : MvPowerSeries σ ℤ) (M : ℝ)
    (hM : ∀ a, ‖((MvPowerSeries.coeff a F:ℤ):ℂ)‖≤M)
    (z : σ→ℂ) (hz : ∀ i,‖z i‖<1) :
    Summable (fun a : σ→₀ℕ => ‖((MvPowerSeries.coeff a F:ℤ):ℂ)*∏ i,z i^a i‖) := by
  let E : (σ→₀ℕ) ≃ (σ→ℕ) := Finsupp.equivFunOnFinite
  have H := (finite_geometric_product_summable (fun i => ‖z i‖) (fun _ => norm_nonneg _) hz).mul_left M
  have H' : Summable (fun a : σ→₀ℕ => M*∏ i,‖z i‖^a i) := E.summable_iff.mpr H
  refine H'.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  rw [norm_mul,norm_prod]
  simp_rw [norm_pow]
  exact mul_le_mul_of_nonneg_right (hM a) (Finset.prod_nonneg fun _ _ => by positivity)

#print axioms bounded_MvSeries_polydisc_summable
end KiwiLean.P3a
