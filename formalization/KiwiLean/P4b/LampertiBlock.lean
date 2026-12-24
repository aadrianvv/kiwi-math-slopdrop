import KiwiLean.P4b.BarrierLimit
import KiwiLean.P4b.LampertiLaw
import KiwiLean.P4b.GridEstimate

/-! Stationary zero-level blocks, their translation law and their product lower bound. -/
namespace KiwiLean.P4b.LampertiLaw
open Filter MeasureTheory ProbabilityTheory Set Real Gauss

variable {h : ℝ} (L : LampertiLaw h)

lemma grid_law {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Centered (L.μ.map (fun ω i ↦ L.X (t i) ω)) (fun i j ↦ R h |t i - t j|) :=
  centered_grid (K := fun x y ↦ R h |x-y|) L.gaussian L.centered L.covariance t

lemma block_positive (hh : 0 < h) (hh' : h < 1)
    {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c) :
    L.μ.real (below L.X s b) * L.μ.real (below L.X t c) ≤
      L.μ.real (below L.X s b ∩ below L.X t c) := by
  refine continuous_blocks L.gaussian L.centered ?_ L.measurable L.paths hs ht hb hc
  intro i j
  rw [L.covariance]
  exact (R_pos hh hh' (abs_nonneg _)).le

lemma translated_grid (a : ℝ) (s : Finset ℝ) :
    gridProb (fun ω t ↦ L.X (a+t) ω) L.μ s = gridProb L.samples L.μ s := by
  let t : ↥s → ℝ := fun i ↦ i
  let u := fun i ↦ a + t i
  have ha := L.grid_law t
  have hb := L.grid_law u
  have he (i j) : R h |u i-u j| = R h |t i-t j| := by simp [u]
  unfold gridProb samples
  rw [orthant_law (gaussian_grid L.gaussian u).aemeasurable,
    orthant_law (gaussian_grid L.gaussian t).aemeasurable]
  exact le_antisymm (slepian_barrier hb ha (fun i ↦ he i i) (fun i j ↦ (he i j).le) 0)
    (slepian_barrier ha hb (fun i ↦ (he i i).symm) (fun i j ↦ (he i j).ge) 0)

lemma translated_zero (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    L.μ.real (below L.X (Icc a (a+T)) 0) = survival L.samples L.μ T := by
  let := (Set.nonempty_Icc.mpr ht).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  have hx : ∀ᵐ ω ∂L.μ, Continuous (fun t ↦ L.X (a+t) ω) :=
    L.paths.mono fun ω hω ↦ hω.comp (continuous_const.add continuous_id)
  have he := grid_tendsto (X := fun ω t ↦ L.X (a+t) ω)
    (fun t ↦ L.measurable (a+t)) hx hz
  simp_rw [L.translated_grid] at he
  refine Eq.trans ?_ (tendsto_nhds_unique he
    (grid_tendsto (X := L.samples) L.measurable L.paths hz))
  unfold survival
  apply congrArg L.μ.real
  ext ω
  constructor
  · intro hω t ht'
    exact hω (a+t) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  · intro hω t ht'
    simpa using hω (t-a) ⟨by linarith [ht'.1],by linarith [ht'.2]⟩

theorem supermul (hh : 0 < h) (hh' : h < 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survival L.samples L.μ s * survival L.samples L.μ t ≤ survival L.samples L.μ (s+t) := by
  rw [← L.translated_zero s ht]
  have h1 := L.block_positive hh hh' (nonempty_Icc.mpr hs)
    (nonempty_Icc.mpr (le_add_of_nonneg_right ht : s ≤ s+t))
    (continuous_const (y := (0:ℝ))) (continuous_const (y := (0:ℝ)))
  refine h1.trans (measureReal_mono ?_)
  intro ω hω u hu
  rcases le_total u s with hu' | hu'
  · exact hω.1 u ⟨hu.1,hu'⟩
  · exact hω.2 u ⟨hu',hu.2⟩

#print axioms translated_zero
#print axioms supermul
end KiwiLean.P4b.LampertiLaw
