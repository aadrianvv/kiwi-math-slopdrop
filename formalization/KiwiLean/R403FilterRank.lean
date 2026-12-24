import Mathlib.Analysis.InnerProductSpace.l2Space
import KiwiLean.R403PacketTrace

/-!
# R403 Part II §3: lifting Fourier filters from rank-one tests

Rank-one coefficients suffice to compute the filtered mixed quadratic
form for every bounded test operator. This avoids distributional Fourier
restriction to a diagonal. The proof uses Bessel domination and Parseval.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Cotlar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*}

private lemma bessel (b : HilbertBasis ι ℂ H) (u v : H) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪u,b i⟫ * ⟪b i,v⟫‖ ≤ ‖u‖ * ‖v‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, norm_inner_symm (𝕜 := ℂ) u]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h (x : H) : √(∑ i ∈ s, ‖⟪b i,x⟫‖ ^ 2) ≤ ‖x‖ :=
    (Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le x)).trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  exact mul_le_mul (h u) (h v) (Real.sqrt_nonneg _) (norm_nonneg _)

private lemma basis_countable [SeparableSpace H] (b : HilbertBasis ι ℂ H) : Countable ι := by
  obtain ⟨f,hf⟩ := exists_dense_seq H
  choose n hn using fun i ↦ hf.exists_dist_lt (b i) (show (0:ℝ) < 1 / 3 by norm_num)
  apply Function.Injective.countable (f := n)
  intro i j h
  by_contra hij
  have he : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), b.orthonormal.inner_eq_zero hij,
      b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one, map_zero]
    norm_num
  have hh := dist_triangle (b i) (f (n i)) (b j)
  rw [h, dist_comm (f (n j))] at hh
  have hi := hn i
  rw [h] at hi
  nlinarith [dist_nonneg (x := b i) (y := b j), hn j]

variable [CompleteSpace H] [SeparableSpace H]

/-- Upgrade a filtered identity on rank-one coefficients to all operators. -/
theorem operator_filter {u v : ℝ → H} {k : ℝ → ℂ} {c : ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ t, ‖u t‖ = ‖u 0‖) (hv' : ∀ t, ‖v t‖ = ‖v 0‖)
    (hk : Integrable k)
    (hr : ∀ y z : H, (∫ t, k t * (⟪u t,y⟫ * ⟪z,v t⟫)) = c * (⟪u 0,y⟫ * ⟪z,v 0⟫))
    (Y : H →L[ℂ] H) :
    (∫ t, k t * ⟪Y (u t),v t⟫) = c * ⟪Y (u 0),v 0⟫ := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have : Countable ι := basis_countable b
  let a (i : ι) (t : ℝ) := ⟪Y (u t),b i⟫ * ⟪b i,v t⟫
  let C := (‖Y‖ * ‖u 0‖) * ‖v 0‖
  have hsum (t : ℝ) : HasSum (fun i ↦ a i t) ⟪Y (u t),v t⟫ := by
    rw [← b.tsum_inner_mul_inner]
    exact (b.summable_inner_mul_inner _ _).hasSum
  have hb (s : Finset ι) (t : ℝ) : ‖∑ i ∈ s, a i t‖ ≤ C := by
    refine (bessel b (Y (u t)) (v t) s).trans ?_
    have h := Y.le_opNorm (u t)
    rw [hu'] at h
    rw [hv']
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hc (i : ι) : Continuous (a i) := by unfold a; fun_prop
  have hi (i : ι) : Integrable (fun t ↦ k t * a i t) := by
    refine (hk.norm.mul_const C).mono' (hk.aestronglyMeasurable.mul
      (hc i).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hb {i} t) (norm_nonneg _)
  have hpartial (s : Finset ι) :
      (∫ t, k t * (∑ i ∈ s, a i t)) = c * (∑ i ∈ s, a i 0) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum s (fun i _ ↦ hi i)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [a,ContinuousLinearMap.adjoint_inner_right] using
      hr (ContinuousLinearMap.adjoint Y (b i)) (b i)
  have hh : Tendsto (fun s : Finset ι ↦ ∫ t, k t * (∑ i ∈ s, a i t))
      atTop (𝓝 (∫ t, k t * ⟪Y (u t),v t⟫)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖k t‖ * C) ?_ ?_
      (hk.norm.mul_const C) ?_
    · exact Eventually.of_forall fun s ↦ hk.aestronglyMeasurable.mul
        (continuous_finsetSum s (fun i _ ↦ hc i)).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb s t) (norm_nonneg _)
    · exact Eventually.of_forall fun t ↦ (tendsto_const_nhds (x := k t)).mul (hsum t)
  simp_rw [hpartial] at hh
  exact tendsto_nhds_unique hh ((tendsto_const_nhds (x := c)).mul (hsum 0))

#print axioms operator_filter
end KiwiLean.R403.Cotlar
