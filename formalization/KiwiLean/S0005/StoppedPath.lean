import KiwiLean.S0005.ModeMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Occupation observations as measurable functions of the stopped path

Evaluation at a varying real argument on the full product of copies of ℂ
is replaced by a limit along a fixed countable grid. For continuous paths
this gives the desired values on the entire nonnegative half-line.
-/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory Filter
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

def gridEval (t : ℝ) (p : ℝ → ℂ) : ℂ :=
  limUnder atTop (fun n : ℕ => p ((⌊t * (n:ℝ)⌋₊:ℝ) / n))

theorem gridEval_meas : Measurable (Function.uncurry gridEval) := by
  let f (n : ℕ) (x : ℝ × (ℝ → ℂ)) := x.2 ((⌊x.1 * (n:ℝ)⌋₊:ℝ) / n)
  have hf (n : ℕ) : StronglyMeasurable (f n) := by
    have hg : Measurable (fun x : ℕ × (ℝ → ℂ) => x.2 ((x.1:ℝ)/n)) :=
      measurable_from_prod_countable_right (fun k => measurable_pi_apply (X := fun _ : ℝ => ℂ) ((k:ℝ)/n))
    exact (hg.comp ((measurable_fst.mul measurable_const).nat_floor.prodMk
      measurable_snd)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l:=atTop) hf).measurable

theorem gridEval_apply {p : ℝ → ℂ} (hp : Continuous p) {t : ℝ} (ht : 0 ≤ t) :
    gridEval t p = p t := by
  exact (hp.continuousAt.tendsto.comp
    ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop)).limUnder_eq

def rawPath (t : ℝ) (a : Mode) (I : List Mode) :=
  (Observations.atTime gridEval t).raw a I

private theorem fixed {f : ℝ → Ω → ℂ} (h : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := h.comp (measurable_const.prodMk measurable_id)

theorem rawPath_meas (t : ℝ) (a : Mode) (I : List Mode) : Measurable (rawPath t a I) := by
  have hm : Measurable (Function.uncurry fun s => rawPath s a I) := raw_measurable gridEval_meas a I
  exact fixed hm t

omit [MeasurableSpace Ω] in
theorem rawPath_eq {p : ℝ → ℂ} (hp : Continuous p) {t : ℝ} (ht : 0 ≤ t)
    {ω : Ω} (he : ∀ s ∈ Icc (0:ℝ) t, p s = W s ω) (a : Mode) (I : List Mode) :
    rawPath t a I p = (Observations.atTime W t).raw a I ω := by
  have hu (i : Mode) :
      (Observations.atTime gridEval t).U i p = (Observations.atTime W t).U i ω := by
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    rw [gridEval_apply hp hs.1,he s hs]
  simp only [rawPath,Observations.raw,hu]
  change a.H (gridEval t p) * _ = a.H (W t ω) * _
  rw [gridEval_apply hp ht, he _ ⟨ht,le_rfl⟩]

omit [MeasurableSpace Ω] in
theorem history_eval {t s : ℝ} (hs : s ∈ Icc (0:ℝ) t) (ω : Ω) :
    history W t ω s = W s ω := by
  rw [history,min_eq_right hs.2,max_eq_right hs.1]

theorem Brownian.history_continuous (h : Brownian μ W) {t : ℝ} (ht : t ≤ 1) :
    ∀ᵐ ω ∂μ, Continuous (history W t ω) := by
  filter_upwards [h.continuous] with ω hω
  exact hω.comp_continuous (g := fun s => W s ω)
    (f := fun r => max 0 (min t r)) (by fun_prop)
    (fun r => ⟨le_max_left ..,max_le zero_le_one ((min_le_left ..).trans ht)⟩)

theorem Brownian.rawPath_history (h : Brownian μ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a : Mode) (I : List Mode) :
    (rawPath t a I ∘ history W t) =ᵐ[μ] (Observations.atTime W t).raw a I := by
  filter_upwards [h.history_continuous ht.2] with ω hω
  exact rawPath_eq hω ht.1 (fun _ hs => history_eval hs ω) a I

#print axioms Brownian.rawPath_history
end KiwiLean.S0005
