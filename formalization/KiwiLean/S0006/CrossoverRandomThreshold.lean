import KiwiLean.S0006.CrossoverCDFLimit
import Mathlib.MeasureTheory.Measure.Basic

/-! Squeezing a random threshold by deterministic thresholds. This avoids
requiring an abstract Slutsky theorem on a common probability space. -/
namespace KiwiLean.S0006
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

theorem random_threshold_lower (μ : Measure Ω) (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ {w | t+δ≤Y w} ≤ μ {w | X w≤Y w} + μ {w | δ≤|X w-t|} := by
  have hh : {w | t+δ≤Y w} ⊆ {w | X w≤Y w} ∪ {w | δ≤|X w-t|} := by
    intro w hw
    by_cases h : X w≤Y w
    · exact Or.inl h
    · right
      have hh' : δ≤X w-t := by dsimp at hw; linarith
      exact hh'.trans (le_abs_self _)
  exact (measure_mono hh).trans (measure_union_le _ _)

theorem random_threshold_upper (μ : Measure Ω) (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ {w | X w≤Y w} ≤ μ {w | t-δ≤Y w} + μ {w | δ≤|X w-t|} := by
  have hh : {w | X w≤Y w} ⊆ {w | t-δ≤Y w} ∪ {w | δ≤|X w-t|} := by
    intro w hw
    by_cases h : t-δ≤Y w
    · exact Or.inl h
    · right
      have hh' : δ≤t-X w := by dsimp at hw; linarith
      change δ≤|X w-t|
      linarith [neg_le_abs (X w-t)]
  exact (measure_mono hh).trans (measure_union_le _ _)

theorem survival_limit_randomThreshold
    (p : ℕ → ℝ) (err g : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hF : ContinuousAt F t)
    (he : ∀ δ>0, Tendsto (fun n => err n δ) atTop (𝓝 0))
    (hg : ∃ ρ>0, ∀ s, dist s t < ρ → Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (t+δ) ≤ p n + err n δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (t-δ) + err n δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hF (ε/3) (by linarith)
  obtain ⟨ρ,hρ,hg⟩ := hg
  let δ := min r ρ / 2
  have hd : 0<δ := by dsimp [δ]; positivity
  have hd' : δ<r := by dsimp [δ]; linarith [min_le_left r ρ]
  have hdρ : δ<ρ := by dsimp [δ]; linarith [min_le_right r ρ]
  have hpF := hclose (show dist (t+δ) t<r by rw [Real.dist_eq]; rw [show t+δ-t=δ by ring,abs_of_pos hd]; exact hd')
  have hmF := hclose (show dist (t-δ) t<r by rw [Real.dist_eq]; rw [show t-δ-t= -δ by ring,abs_neg,abs_of_pos hd]; exact hd')
  have hdp : dist (t+δ) t<ρ := by rw [Real.dist_eq]; rw [show t+δ-t=δ by ring,abs_of_pos hd]; exact hdρ
  have hdm : dist (t-δ) t<ρ := by rw [Real.dist_eq]; rw [show t-δ-t= -δ by ring,abs_neg,abs_of_pos hd]; exact hdρ
  have hgp := Metric.tendsto_nhds.mp (hg (t+δ) hdp) (ε/3) (by linarith)
  have hgm := Metric.tendsto_nhds.mp (hg (t-δ) hdm) (ε/3) (by linarith)
  have herror := Metric.tendsto_nhds.mp (he δ hd) (ε/3) (by linarith)
  filter_upwards [hgp,hgm,herror,hlo δ hd,hhi δ hd] with n hp hm heN hl hu
  rw [Real.dist_eq] at hpF hmF hp hm heN ⊢
  rw [sub_zero] at heN
  have hpF' := abs_lt.mp hpF
  have hmF' := abs_lt.mp hmF
  have hp' := abs_lt.mp hp
  have hm' := abs_lt.mp hm
  have heN' := abs_lt.mp heN
  apply abs_lt.mpr
  constructor <;> linarith

/-- Local version of the cdf sandwich: the approximating cdf need only
converge near the continuity point, not at a remote jump. -/
theorem cdf_limit_local_sandwich
    (p e : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ)
    (hF : ContinuousAt F t) (he : Tendsto e atTop (𝓝 0))
    (hg : ∃ ρ>0, ∀ s, dist s t < ρ → Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (t-δ) ≤ p n + e n/δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (t+δ) + e n/δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  have H := survival_limit_randomThreshold p (fun n δ => e n/δ)
    (fun n s => g n (-s)) (fun s => F (-s)) (-t)
  have hc : ContinuousAt (fun s : ℝ => F (-s)) (-t) :=
    hF.comp_of_eq continuous_neg.continuousAt (neg_neg t)
  have he' (δ : ℝ) (_hδ : 0<δ) : Tendsto (fun n => e n/δ) atTop (𝓝 0) := by
    simpa using he.div_const δ
  obtain ⟨ρ,hρ,hhg⟩ := hg
  have hg' : ∃ r>0, ∀ s, dist s (-t)<r →
      Tendsto (fun n => g n (-s)) atTop (𝓝 (F (-s))) := by
    refine ⟨ρ,hρ,fun s hs => hhg (-s) ?_⟩
    rw [Real.dist_eq] at hs ⊢
    convert hs using 1
    rw [show -s-t=-(s- -t) by ring,abs_neg]
  have hl' (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop, g n (-(-t+δ))≤p n+e n/δ := by
    simpa only [neg_add,neg_neg,sub_eq_add_neg] using hlo δ hδ
  have hu' (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop, p n≤g n (-(-t-δ))+e n/δ := by
    rw [show -(-t-δ)=t+δ by ring]
    exact hhi δ hδ
  simpa only [neg_neg] using H hc he' hg' hl' hu'

#print axioms survival_limit_randomThreshold
#print axioms cdf_limit_local_sandwich
end KiwiLean.S0006
