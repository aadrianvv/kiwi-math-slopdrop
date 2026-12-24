import KiwiLean.R007.TerminalReserve
import Mathlib.MeasureTheory.Measure.Real
/-! Exact endpoint likelihood and its use for measurable outside
tests. The size-conditioned bridge does not treat the terminal arrays
as independent of the target: it reweights by their actual atom. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

def residualMass (ν:Measure ℕ) (n t:ℕ) : ℝ :=
  if t≤n then ν.real {n-t} else 0

def sizeEvent {Ω:Type*} (T:Ω→ℕ) (n:ℕ) : Set (Ω×ℕ) := {z | T z.1+z.2=n}

theorem size_fiber_weight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ν:Measure ℕ) [IsFiniteMeasure ν] (T:Ω→ℕ) (hT:Measurable T)
    (B:Set Ω) (hB:MeasurableSet B) (n:ℕ) :
    (μ.prod ν).real {z:Ω×ℕ | z.1∈B ∧ T z.1+z.2=n} =
      ∫ x in B,residualMass ν n (T x) ∂μ := by
  let D (t:ℕ):ℝ≥0∞ := if t≤n then ν {n-t} else 0
  let E := {z:Ω×ℕ | z.1∈B ∧ T z.1+z.2=n}
  have me : MeasurableSet E := (hB.preimage measurable_fst).inter
    ((measurableSet_singleton n).preimage ((hT.comp measurable_fst).add measurable_snd))
  have L : (μ.prod ν) E = ∫⁻x in B,D (T x) ∂μ := by
    rw [Measure.prod_apply me,←lintegral_indicator hB]
    apply lintegral_congr_ae; apply ae_of_all;intro x
    change ν ((Prod.mk x)⁻¹' E) = B.indicator (fun x=>D (T x)) x
    by_cases h : x∈B
    · rw [indicator_of_mem h];dsimp only [D]
      by_cases htx:T x≤n
      · rw [ite_eq_left htx]
        congr 1;ext y;change (x∈B ∧ T x+y=n) ↔ y=n-T x;simp only [h,true_and];omega
      · rw [ite_eq_right htx]
        have hj : (Prod.mk x)⁻¹' E=∅ := by
          ext y;change (x∈B ∧ T x+y=n) ↔ False;simp only [h,true_and,iff_false];omega
        rw [hj,measure_empty]
    · rw [indicator_of_notMem h]
      have hj : (Prod.mk x)⁻¹' E=∅ := by
        ext y;change (x∈B ∧ T x+y=n) ↔ False;tauto
      rw [hj,measure_empty]
  change ((μ.prod ν) E).toReal=_
  rw [L,←integral_toReal (μ:=μ.restrict B) (f:=fun x=>D (T x)) (((measurable_of_countable D).comp hT).aemeasurable)]
  · apply integral_congr_ae;apply ae_of_all;intro x
    by_cases h:T x≤n <;> simp [D,residualMass,h,measureReal_def]
  · apply ae_of_all;intro x;dsimp [D];split_ifs <;> simp

/-- DCT version of the endpoint reweighting on a common outside-space
coupling. Only the local residual mass needs a pointwise limit; no
uniform convergence in the test B, and no residual target independence. -/
theorem size_fiber_convergence {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (ν:ℕ→Measure ℕ) [∀j,IsProbabilityMeasure (ν j)] (T:ℕ→Ω→ℕ) (hT:∀j,Measurable (T j))
    (n:ℕ→ℕ) (s:ℕ→ℝ) (W:Ω→ℝ) (C:ℝ) (B:Set Ω) (hB:MeasurableSet B)
    (hcap:∀j x, ‖s j*residualMass (ν j) (n j) (T j x)‖≤C)
    (hconv:∀ᵐ x ∂μ, Tendsto (fun j=>s j*residualMass (ν j) (n j) (T j x)) atTop (𝓝 (W x))) :
    Tendsto (fun j=>s j*(μ.prod (ν j)).real {z:Ω×ℕ | z.1∈B ∧ T j z.1+z.2=n j}) atTop
      (𝓝 (∫ x in B,W x ∂μ)) := by
  have H := tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun _=>C)
    (fun j=>(measurable_const.mul ((measurable_of_countable (residualMass (ν j) (n j))).comp (hT j))).aestronglyMeasurable)
    (integrable_const C) (fun j=>ae_of_all _ (hcap j)) (ae_restrict_of_ae hconv)
  refine H.congr' (Eventually.of_forall fun j=>?_)
  change (∫ x in B,s j*residualMass (ν j) (n j) (T j x) ∂μ) = s j*(μ.prod (ν j)).real {z:Ω×ℕ | z.1∈B ∧ T j z.1+z.2=n j}
  rw [size_fiber_weight μ (ν j) (T j) (hT j) B hB (n j),integral_const_mul]

#print axioms size_fiber_weight
#print axioms size_fiber_convergence
end KiwiLean.R007.BlockFourier
