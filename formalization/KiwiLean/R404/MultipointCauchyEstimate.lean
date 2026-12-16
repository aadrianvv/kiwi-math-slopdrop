import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! R404: quantitative finite-product normalization, and uniqueness of
limits of a family admitting arbitrarily precise common approximants. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace KiwiLean.R404

theorem abs_prod_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) {e : ℝ}
    (he₁ : e ≤ 1) (hu : ∀ i ∈ s, |u i - 1| ≤ e) :
    |(∏ i ∈ s, u i) - 1| ≤ ((2 : ℝ)^s.card - 1) * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hni ih =>
    have hi := hu i (Finset.mem_insert_self _ _)
    have hrest := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    have hbound : |u i| ≤ 2 := by
      calc
        _ = |(u i - 1) + 1| := by rw [sub_add_cancel]
        _ ≤ |u i - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 2 := by rw [abs_one]; linarith only [hi,he₁]
    rw [Finset.prod_insert hni,Finset.card_insert_of_notMem hni,pow_succ]
    calc
      _ = |(u i - 1) + u i * ((∏ j ∈ s, u j) - 1)| := by congr 1; ring
      _ ≤ |u i - 1| + |u i * ((∏ j ∈ s, u j) - 1)| := abs_add_le _ _
      _ ≤ e + 2 * (((2 : ℝ)^s.card - 1) * e) := by
        rw [abs_mul]
        exact add_le_add hi (mul_le_mul hbound hrest (abs_nonneg _) (by norm_num))
      _ = _ := by ring

/-- A relative normalizer error multiplies the bounded, normalized
event mass, not the diverging small-scale reference normalizer. -/
theorem abs_sub_normalized_le {N M u e B : ℝ} (hM : 0 < M) (hu : 0 ≤ u)
    (he : 0 ≤ e) (he₁ : e ≤ 1/2) (hr : |N/M - 1| ≤ e) (hB : N*u ≤ B) :
    |N*u - M*u| ≤ 2*B*e := by
  have hn : M/2 ≤ N := by
    have H := (abs_le.mp hr).1
    have h := (le_div_iff₀ hM).mp (show (1/2 : ℝ) ≤ N/M by linarith only [H,he₁])
    linarith only [h]
  have hMu : M*u ≤ 2*B := by
    have h := mul_le_mul_of_nonneg_right hn hu
    linarith only [h,hB]
  calc
    _ = |(N/M - 1) * (M*u)| := by
      congr 1
      field_simp [hM.ne']
    _ = |N/M - 1| * (M*u) := by rw [abs_mul,abs_of_nonneg (mul_nonneg hM.le hu)]
    _ ≤ e*(2*B) := mul_le_mul hr hMu (mul_nonneg hM.le hu) he
    _ = _ := by ring

/-- The precision may change the approximant and the threshold for
each member of the family, but not the approximant across members. -/
theorem common_limit_of_approximation {ι X : Type*} [Nonempty ι]
    {l : Filter X} [NeBot l] (f : ι → X → ℝ)
    (h : ∀ ε > 0, ∃ a : ℝ, ∀ i, ∀ᶠ x in l, |f i x - a| ≤ ε) :
    ∃ L : ℝ, ∀ i, Tendsto (f i) l (𝓝 L) := by
  let i₀ : ι := Classical.choice inferInstance
  have hc : Cauchy (l.map (f i₀)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨a,ha⟩ := h (ε/3) (by positivity)
    let t := {v : ℝ | |v-a| ≤ ε/3}
    refine ⟨t,ha i₀,?_⟩
    intro x hx y hy
    change |x-a| ≤ ε/3 at hx
    change |y-a| ≤ ε/3 at hy
    rw [Real.dist_eq]
    calc
      _ = |(x-a)-(y-a)| := by congr 1; ring
      _ ≤ |x-a| + |y-a| := by
        rw [sub_eq_add_neg (x-a) (y-a)]
        simpa only [abs_neg] using abs_add_le (x-a) (-(y-a))
      _ < ε := by linarith only [hx,hy,hε]
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨L,fun i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨a,ha⟩ := h (ε/4) (by positivity)
  have he := (Metric.tendsto_nhds.mp hL) (ε/4) (by positivity)
  obtain ⟨x,hx,hy⟩ := ((ha i₀).and he).exists
  have hy' : |f i₀ x-L| < ε/4 := Real.dist_eq _ _ ▸ hy
  have ham : |a-L| ≤ |f i₀ x-a| + |f i₀ x-L| := by
    calc
      _ = |(f i₀ x-L)-(f i₀ x-a)| := by congr 1; ring
      _ ≤ _ := by
        rw [sub_eq_add_neg (f i₀ x-L) (f i₀ x-a)]
        simpa only [abs_neg,add_comm] using abs_add_le (f i₀ x-L) (-(f i₀ x-a))
  filter_upwards [ha i] with y hy
  rw [Real.dist_eq]
  have hh : |f i y-L| ≤ |f i y-a| + |a-L| := by
    calc
      _ = |(f i y-a)+(a-L)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith only [hy,hx,hy',ham,hh,hε]

#print axioms abs_prod_sub_one_le
#print axioms abs_sub_normalized_le
#print axioms common_limit_of_approximation

end KiwiLean.R404
