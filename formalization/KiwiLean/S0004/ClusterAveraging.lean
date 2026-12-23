import KiwiLean.S0004.PolygonalCluster
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! S0004 §4: uniform control of scaled polygonal volumes and convergence
after averaging over random endpoint parameters. No uniformity of the
pointwise limits in the parameters is needed. -/
namespace KiwiLean.S0004

open MeasureTheory Filter Set
open scoped BigOperators Topology

variable {m : ℕ}

lemma polygonalPoly_mono (x : ℕ → ℝ) {U V : Fin m → ℝ} (h : ∀ i, U i ≤ V i) :
    PolygonalPoly x U ⊆ PolygonalPoly x V := by
  intro d hd
  exact ⟨fun i => ⟨(hd.1 i).1,((hd.1 i).2).trans (h i)⟩,hd.2⟩

lemma polygonalPoly_volume_ne_top (x : ℕ → ℝ) (U : Fin m → ℝ) :
    volume (PolygonalPoly x U) ≠ ⊤ := by
  have H : PolygonalPoly x U ⊆ Icc (fun _ => 0) U := fun _ h =>
    ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩
  exact ((measure_mono H).trans_lt isCompact_Icc.measure_lt_top).ne

lemma measurable_polygonalPoly_volume {Ω : Type*} [MeasurableSpace Ω]
    (x : ℕ → ℝ) (U : Ω → Fin m → ℝ) (hU : ∀ i, Measurable (fun ω => U ω i)) :
    Measurable (fun ω => volume.real (PolygonalPoly x (U ω))) := by
  let Q : Set (Ω × (Fin m → ℝ)) := {p | p.2 ∈ PolygonalPoly x (U p.1)}
  have coord (i : Fin m) : Measurable (fun p : Ω × (Fin m → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have prev (i : Fin m) : Measurable (fun p : Ω × (Fin m → ℝ) => prevHeight p.2 i) := by
    by_cases h : 0 < i.val
    · simpa only [prevHeight,dite_eq_left h] using coord (⟨i.val-1,by omega⟩ : Fin m)
    · simp only [prevHeight,dite_eq_right h]; exact measurable_const
  have next (i : Fin m) : Measurable (fun p : Ω × (Fin m → ℝ) => nextHeight p.2 i) := by
    by_cases h : i.val+1 < m
    · simpa only [nextHeight,dite_eq_left h] using coord (⟨i.val+1,h⟩ : Fin m)
    · simp only [nextHeight,dite_eq_right h]; exact measurable_const
  have hQ : MeasurableSet Q := by
    change MeasurableSet ({p : Ω × (Fin m → ℝ) | ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ U p.1 i} ∩
      {p : Ω × (Fin m → ℝ) | ConcaveChain x p.2})
    apply MeasurableSet.inter
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (coord i)).inter
        (measurableSet_le (coord i) ((hU i).comp measurable_fst))
    · unfold ConcaveChain
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        ((measurable_const.mul (prev i)).add (measurable_const.mul (next i))) (measurable_const.mul (coord i))
  exact (measurable_measure_prodMk_left (ν := volume) hQ).ennreal_toReal

noncomputable def clusterCoeff (n : ℕ) (a s b : ℝ) (z : ℕ → ℝ) : ℝ :=
  let γ := (s-a)*(b-s)/(b-a)
  γ * gapsProd z n * volume.real (dropSimplex (ι := Fin (n+1)) 1) / γ^(n+1)

lemma clusterCoeff_pos (n : ℕ) {a s b : ℝ} (has : a < s) (hsb : s < b)
    (z : ℕ → ℝ) (hz : StrictMono z) : 0 < clusterCoeff n a s b z := by
  have hγ : 0 < (s-a)*(b-s)/(b-a) :=
    div_pos (mul_pos (sub_pos.mpr has) (sub_pos.mpr hsb)) (sub_pos.mpr (has.trans hsb))
  exact div_pos (mul_pos (mul_pos hγ (gapsProd_pos z hz n)) unit_dropSimplex_volume_pos) (pow_pos hγ _)

private lemma clusterScaleAlgebra (g d c h : ℝ) (k : ℕ) :
    (g*d*c/g^k)*h^k = (g*d)*((h/g)^k*c) := by
  rw [div_pow]
  simp only [div_eq_mul_inv]
  ac_rfl

lemma scaled_polygonalPoly_limit (n : ℕ) {a s b h : ℝ} (has : a < s) (hsb : s < b) (hh : 0 ≤ h)
    (z : ℕ → ℝ) (hz : StrictMono z) (U : ℝ → Fin (n+1) → ℝ)
    (hu : ∀ i, Tendsto (fun e => U e i) (𝓝[>] (0:ℝ)) (𝓝 h))
    (hu0 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ U e i) :
    Tendsto (fun e => volume.real (PolygonalPoly (clusterSites n a s b e z) (U e)) / e^n)
      (𝓝[>] (0:ℝ)) (𝓝 (clusterCoeff n a s b z * h^(n+1))) := by
  let γ := (s-a)*(b-s)/(b-a)
  have heq : clusterCoeff n a s b z * h^(n+1) =
      (γ*gapsProd z n) * ((h/γ)^(n+1)*volume.real (dropSimplex (ι := Fin (n+1)) 1)) := by
    exact clusterScaleAlgebra γ (gapsProd z n) (volume.real (dropSimplex (ι := Fin (n+1)) 1)) h (n+1)
  rw [heq]
  exact tendsto_scaled_polygonalPoly n a s b h has hsb hh z hz U hu hu0

/-- Uniform in *all* choices of the ceilings, supplied only their common
upper bound B. Obtained by monotonicity and the genuine constant-ceiling
limit, not by assuming an analytic domination theorem. -/
theorem eventually_scaled_polygonalPoly_uniform (n : ℕ) {a s b B : ℝ}
    (has : a < s) (hsb : s < b) (hB : 0 ≤ B) (z : ℕ → ℝ) (hz : StrictMono z) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ U : Fin (n+1) → ℝ, (∀ i, U i ≤ B) →
      ‖volume.real (PolygonalPoly (clusterSites n a s b e z) U) / e^n‖ ≤
        clusterCoeff n a s b z * B^(n+1) + 1 := by
  have H := scaled_polygonalPoly_limit n has hsb hB z hz (fun _ _ => B)
    (fun _ => tendsto_const_nhds) (.of_forall fun _ _ => hB)
  have hcut := H.eventually_lt_const (lt_add_one _)
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hcut,h1] with e hcut he
  intro U hu
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg measureReal_nonneg (pow_nonneg he.le n))]
  exact le_trans (div_le_div_of_nonneg_right (measureReal_mono (polygonalPoly_mono _ hu)
    (polygonalPoly_volume_ne_top _ _)) (pow_nonneg he.le n)) hcut.le

/-- The §4 limit may actually be passed through an integral over the endpoint
heights: bounded measurable ceilings suffice, including random zero limits. -/
theorem integral_scaled_polygonalPoly_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ) {a s b B : ℝ}
    (has : a < s) (hsb : s < b) (hB : 0 ≤ B) (z : ℕ → ℝ) (hz : StrictMono z)
    (U : ℝ → Ω → Fin (n+1) → ℝ) (h : Ω → ℝ)
    (hUm : ∀ e i, Measurable (fun ω => U e ω i))
    (hUb : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ω i, 0 ≤ U e ω i ∧ U e ω i ≤ B)
    (hh : ∀ ω, 0 ≤ h ω)
    (hlim : ∀ ω i, Tendsto (fun e => U e ω i) (𝓝[>] (0:ℝ)) (𝓝 (h ω))) :
    Tendsto (fun e => ∫ ω, volume.real (PolygonalPoly (clusterSites n a s b e z) (U e ω)) / e^n ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ ω, clusterCoeff n a s b z * (h ω)^(n+1) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => clusterCoeff n a s b z * B^(n+1) + 1)
  · exact .of_forall fun e => ((measurable_polygonalPoly_volume _ _ (hUm e)).div_const _).aestronglyMeasurable
  · filter_upwards [hUb,eventually_scaled_polygonalPoly_uniform n has hsb hB z hz] with e hu he
    exact .of_forall fun ω => he (U e ω) (fun i => (hu ω i).2)
  · exact integrable_const _
  · exact .of_forall fun ω => scaled_polygonalPoly_limit n has hsb (hh ω) z hz
      (fun e => U e ω) (hlim ω) (hUb.mono fun e hu i => (hu ω i).1)

/-- Two nonempty chain assignments after averaging over common endpoint
parameters (no independence assumption on the two ceilings). This is the
summand required in the strictness polynomial. -/
theorem integral_product_cluster_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (k l : ℕ) {a s b B : ℝ}
    (has : a < s) (hsb : s < b) (hB : 0 ≤ B)
    (z w : ℕ → ℝ) (hz : StrictMono z) (hw : StrictMono w)
    (U : ℝ → Ω → Fin (k+1) → ℝ) (V : ℝ → Ω → Fin (l+1) → ℝ) (u v : Ω → ℝ)
    (hUm : ∀ e i, Measurable (fun ω => U e ω i)) (hVm : ∀ e i, Measurable (fun ω => V e ω i))
    (hUb : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ω i, 0 ≤ U e ω i ∧ U e ω i ≤ B)
    (hVb : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ω i, 0 ≤ V e ω i ∧ V e ω i ≤ B)
    (hu : ∀ ω, 0 ≤ u ω) (hv : ∀ ω, 0 ≤ v ω)
    (hUlim : ∀ ω i, Tendsto (fun e => U e ω i) (𝓝[>] (0:ℝ)) (𝓝 (u ω)))
    (hVlim : ∀ ω i, Tendsto (fun e => V e ω i) (𝓝[>] (0:ℝ)) (𝓝 (v ω))) :
    Tendsto (fun e => ∫ ω,
        (volume.real (PolygonalPoly (clusterSites k a s b e z) (U e ω)) / e^k) *
        (volume.real (PolygonalPoly (clusterSites l a s b e w) (V e ω)) / e^l) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ ω,
        (clusterCoeff k a s b z * (u ω)^(k+1))*(clusterCoeff l a s b w * (v ω)^(l+1)) ∂μ)) := by
  let C := clusterCoeff k a s b z * B^(k+1) + 1
  let D := clusterCoeff l a s b w * B^(l+1) + 1
  have hc : 0 ≤ C := by
    exact add_nonneg (mul_nonneg (clusterCoeff_pos k has hsb z hz).le (pow_nonneg hB _)) zero_le_one
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*D)
  · exact .of_forall fun e => (((measurable_polygonalPoly_volume _ _ (hUm e)).div_const _).mul
      ((measurable_polygonalPoly_volume _ _ (hVm e)).div_const _)).aestronglyMeasurable
  · filter_upwards [hUb,hVb,eventually_scaled_polygonalPoly_uniform k has hsb hB z hz,
      eventually_scaled_polygonalPoly_uniform l has hsb hB w hw] with e hU hV hu' hv'
    apply Filter.Eventually.of_forall
    intro ω
    rw [norm_mul]
    exact mul_le_mul (hu' (U e ω) fun i => (hU ω i).2) (hv' (V e ω) fun i => (hV ω i).2)
      (norm_nonneg _) hc
  · exact integrable_const _
  · exact .of_forall fun ω =>
      (scaled_polygonalPoly_limit k has hsb (hu ω) z hz (fun e => U e ω)
        (hUlim ω) (hUb.mono fun e h i => (h ω i).1)).mul
      (scaled_polygonalPoly_limit l has hsb (hv ω) w hw (fun e => V e ω)
        (hVlim ω) (hVb.mono fun e h i => (h ω i).1))

end KiwiLean.S0004
