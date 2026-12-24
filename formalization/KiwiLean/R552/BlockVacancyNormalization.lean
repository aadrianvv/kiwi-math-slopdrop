import KiwiLean.R552.MesoscopicVacancies
import KiwiLean.R552.MesoscopicTest

/-! # Exact reference-block vacancy normalization

The constant c=d h(0) is determined by the ordinary block Gibbs
mean, not prescribed separately. Its normalization controls the
factor 1+xc in the exact derivative identity.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem vacancyCount_univ (M : Finset (Sym2 V)) :
    vacancyCount Finset.univ M = ((free M).card : ℝ) := by
  simp only [vacancyCount,freeTest_singleton,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [show (Finset.univ : Finset V).filter (· ∈ free M) = free M by ext; simp]

theorem vacancyMean_univ (x : ℝ) :
    vacancyMean G x Finset.univ =
      ((Fintype.card V:ℝ)*matchValue G x - 2*x*matchDerivative G x)/matchValue G x := by
  rw [← weightedStatistic_const_one G x]
  simp only [vacancyMean,weightedStatistic,gibbsMean,deletionStatistic,vacancyCount_univ,
    Finset.sum_const,nsmul_eq_mul,mul_one]

theorem reference_vacancy_normalization (q d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : ℕ → ℝ) {c : ℝ} (he : ∀ r ≤ d, leftTest d h r-x*rightTest h r = c-r) :
    (1+x*c)*vacancyMean (blockGraph q d) x Finset.univ = (Fintype.card (BlockVertices q d):ℝ) := by
  let H := blockGraph q d
  let n := (Fintype.card (BlockVertices q d):ℝ)
  let Z := matchValue H x
  let Z' := matchDerivative H x
  have hS := test_identity H (blockGraph_regular q d) x c h he
  have hW := weighted_deletion_block q d x h
  have hI : n*c*Z = 2*(1+x*c)*Z' := by
    have H' := hS.symm.trans (sub_eq_zero.mpr hW.symm)
    change n*c*Z - 2*(1+x*c)*Z' = 0 at H'
    exact sub_eq_zero.mp H'
  have hZ : 0 < Z := matchValue_pos H hx
  change (1+x*c)*vacancyMean H x Finset.univ = n
  rw [vacancyMean_univ]
  change (1+x*c)*((n*Z-2*x*Z')/Z) = n
  field_simp [hZ.ne']
  linear_combination x*hI

theorem vacancy_scale_from_tau {x d τ : ℝ} (hd : 0 < d)
    (hm : x*τ^2 = d) : x*d*(τ/d)^2 = 1 := by
  field_simp [hd.ne']
  simpa only [one_mul,mul_one] using hm

theorem neighbor_vacancyMean_le {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/d ≤ 1/4) (hm : x*τ^2 = d) (u : V) :
    vacancyMean G x (G.neighborFinset u) ≤ 2*τ := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hp (v : V) : freeProbability G x {v} ≤ 2*(τ/d) := by
    simpa only [avoidVertices_empty] using
      (vacancy_after_small_deletion G hreg hd hx hxU (div_pos hτ hdR) hτU
        (vacancy_scale_from_tau hdR hm) ∅ (by simp) (Finset.notMem_empty v)).2
  rw [vacancyMean_eq]
  calc
    _ ≤ ∑ _v ∈ G.neighborFinset u, 2*(τ/d) := Finset.sum_le_sum fun v _ => hp v
    _ = (d:ℝ)*(2*(τ/d)) := by
      rw [Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,hreg u]
    _ = _ := by field_simp [hdR.ne']

theorem reference_test_denominator_le {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/d ≤ 1/4) (hm : x*τ^2 = d)
    (h : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ r ≤ d, leftTest d h r-x*rightTest h r = c-r) :
    1+x*c ≤ 2*(d:ℝ)/τ := by
  let H := blockGraph q d
  let n := (Fintype.card (BlockVertices q d):ℝ)
  have hn : 0 < n := by
    dsimp [n]
    simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,Nat.cast_add]
    positivity
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hp (v : BlockVertices q d) : (τ/(d:ℝ))/2 ≤ freeProbability H x {v} := by
    simpa only [avoidVertices_empty] using
      (vacancy_after_small_deletion H (blockGraph_regular q d) hd hx hxU (div_pos hτ hdR) hτU
        (vacancy_scale_from_tau hdR hm) ∅ (by simp) (Finset.notMem_empty v)).1
  have hE : n*(τ/(d:ℝ))/2 ≤ vacancyMean H x Finset.univ := by
    rw [vacancyMean_eq]
    calc
      _ = ∑ _v : BlockVertices q d, (τ/(d:ℝ))/2 := by simp [nsmul_eq_mul,n]; ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => hp v
  have HH := mul_le_mul_of_nonneg_left hE (show 0 ≤ 1+x*c by positivity)
  have heq : (1+x*c)*vacancyMean H x Finset.univ = n :=
    reference_vacancy_normalization q d hx.le h he
  rw [heq] at HH
  rw [le_div_iff₀ hτ]
  apply le_of_mul_le_mul_left _ (show 0 < n/(2*d) by positivity)
  calc
    _ = (1+x*c)*(n*(τ/(d:ℝ))/2) := by ring
    _ ≤ n := HH
    _ = _ := by field_simp [hdR.ne']

#print axioms reference_test_denominator_le

end KiwiLean.R552
