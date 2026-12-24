import KiwiLean.P5e.SegmentExcluded

/-! Independent planar Gaussian increments and a deterministic start
supply the finite history law. No invariance principle or identification
of random walk and Brownian exponents is used. -/
namespace KiwiLean.P5e
open Filter MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Trajectory} {N : ℕ} {h : ℝ}

theorem GaussianMesh.of_increments (hm : Measurable X)
    (h₀ : ∀ᵐ ω ∂μ, X ω 0 = 0)
    (hl : ∀ i < N, μ.map (delta i ∘ X) = planar h)
    (hi : iIndepFun (fun j : Fin N ↦ delta j.val ∘ X) μ) :
    GaussianMesh h N X μ := by
  refine ⟨hm,hl,fun i hiN ↦ ?_⟩
  let j : Fin N := ⟨i,hiN⟩
  let S := Iio j
  let T : Finset (Fin N) := {j}
  have hd : Disjoint S T := by simp [S,T]
  have hu := hi.indepFun_finset S T hd (fun t ↦ (delta_meas t.val).comp hm)
  let inc (w : S → Plane) (l : ℕ) :=
    if hl : l < i then w ⟨⟨l,hl.trans hiN⟩,mem_Iio.mpr hl⟩ else 0
  let recov (w : S → Plane) (k : ℕ) :=
    if k ≤ i then ∑ l ∈ range k, inc w l else 0
  have hc : Measurable recov := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k ≤ i
    · simp only [recov,ite_eq_left hk]
      refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
      by_cases hl : l < i
      · simp only [inc,dite_eq_left hl]; exact measurable_pi_apply _
      · simp only [inc,dite_eq_right hl]; exact measurable_const
    simp only [recov,ite_eq_right hk]; exact measurable_const
  refine (hu.comp hc (measurable_pi_apply (show T from ⟨j,mem_singleton_self j⟩))).congr
    ?_ (ae_of_all _ fun _ ↦ rfl)
  filter_upwards [h₀] with ω hw
  funext k
  change recov (fun t : S ↦ delta t.val.val (X ω)) k = past i (X ω) k
  unfold recov past
  split
  next hk =>
    have he (l : ℕ) (hl : l ∈ range k) :
        inc (fun t : S ↦ delta t.val.val (X ω)) l = X ω (l+1)-X ω l := by
      simp only [inc,dite_eq_left ((mem_range.mp hl).trans_le hk),delta]
    rw [sum_congr rfl he,sum_range_sub,hw,sub_zero]
  · rfl

/-- Only the equal-grid Brownian axioms used in the ordered segment test. -/
structure PlanarLaw (Y : Ω → ℝ → Plane) (μ : Measure Ω) : Prop where
  continuous : ∀ ω, Continuous (Y ω)
  meas : ∀ t, Measurable (fun ω ↦ Y ω t)
  start : ∀ᵐ ω ∂μ, Y ω 0 = 0
  increments : ∀ N : ℕ, 0 < N → ∀ i < N,
    μ.map (delta i ∘ sample N ∘ Y) = planar (N:ℝ)⁻¹
  independent : ∀ N : ℕ, 0 < N →
    iIndepFun (fun j : Fin N ↦ delta j.val ∘ sample N ∘ Y) μ

variable {Y : Ω → ℝ → Plane}

theorem PlanarLaw.mesh (H : PlanarLaw Y μ) (N : ℕ) (hn : 0 < N) :
    GaussianMesh (N:ℝ)⁻¹ N (sample N ∘ Y) μ := by
  refine GaussianMesh.of_increments (Measurable.of_eval fun _ ↦ H.meas _) ?_
    (H.increments N hn) (H.independent N hn)
  simpa [Function.comp_def,sample] using H.start

theorem PlanarLaw.exclusion [IsProbabilityMeasure μ] (H : PlanarLaw Y μ) :
    ∀ᵐ ω ∂μ, ∀ p d : Plane, 0 < d.1 → ¬ Tracks (Y ω) p d :=
  no_ordered_segment H.continuous H.mesh

#print axioms PlanarLaw.exclusion
end
end KiwiLean.P5e