import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Any nonzero atom of a probability is dominated by a largest atom.
Adding an independent nonnegative variable with unbounded support
strictly lowers that largest possible mass at every prescribed point. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem exists_max_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : μ {a} ≠ 0) :
    ∃ t : ℝ, 0<μ {t} ∧ ∀ x : ℝ, μ {x}≤μ {t} := by
  let f := fun x : ℝ => μ.real {x}
  have hs : Summable f := summable_of_sum_le (fun _=>measureReal_nonneg) (c:=1) (fun u => by
    change (∑x∈u,μ.real {x}) ≤ 1
    rw [sum_measureReal_singleton]
    exact measureReal_le_one)
  have hc : 0 < f a := ENNReal.toReal_pos ha (measure_ne_top μ _)
  have he := hs.tendsto_cofinite_zero.eventually_lt_const hc
  have hf : {x : ℝ | f a ≤ f x}.Finite := by
    simpa only [eventually_cofinite,not_lt] using he
  let A := hf.toFinset
  have hA : A.Nonempty := ⟨a,hf.mem_toFinset.mpr (show f a≤f a from le_rfl)⟩
  obtain ⟨t,ht,htmax⟩ := Finset.exists_max_image A f hA
  have hft : f a≤f t := hf.mem_toFinset.mp ht
  refine ⟨t,(ENNReal.toReal_pos_iff.mp (hc.trans_le hft)).1,?_⟩
  intro x
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
  by_cases hx : f a≤f x
  · exact htmax x (hf.mem_toFinset.mpr hx)
  · exact (le_of_not_ge hx).trans hft

theorem product_atom_bound (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0≤x) (z : ℝ) (p : ℝ≥0∞) (hp : ∀ x : ℝ,μ {x}≤p) :
    (ρ.prod μ) {yx : ℝ×ℝ | yx.2+yx.1=z} ≤ p*ρ (Set.Iic z) := by
  let E := {yx : ℝ×ℝ | yx.2+yx.1=z}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
  rw [Measure.prod_apply hE]
  have hb (y : ℝ) : μ (Prod.mk y ⁻¹' E) ≤ (Set.Iic z).indicator (fun _ => p) y := by
    have e : Prod.mk y ⁻¹' E = {z-y} := by ext x; change x+y=z ↔ x=z-y; constructor <;> intro h <;> linarith
    rw [e]
    by_cases h : y≤z
    · rw [Set.indicator_of_mem (show y∈Set.Iic z from h)]; exact hp _
    · rw [Set.indicator_of_notMem (show y∉Set.Iic z from h)]
      have hS : ({z-y}:Set ℝ) ⊆ {x : ℝ | ¬0≤x} := by
        intro x hx hx'
        have he : x=z-y := hx
        linarith
      exact le_of_eq (measure_mono_null hS (ae_iff.mp hn))
  apply (lintegral_mono hb).trans_eq
  rw [lintegral_indicator measurableSet_Iic,lintegral_const, Measure.restrict_apply_univ]

/-- It suffices that the distribution of mX equals X' + R, where X' is
independent of an unbounded R and has the same nonnegative law as X. -/
theorem atomless_of_shift_smoothing (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hn : ∀ᵐ x ∂μ, 0≤x) (hInf : ∀ t : ℝ, 0<ρ (Set.Ioi t)) (m : ℝ)
    (hsm : ∀ t : ℝ, μ {t}=(ρ.prod μ) {yx : ℝ×ℝ | yx.2+yx.1=m*t}) :
    ∀ x : ℝ, μ {x}=0 := by
  intro a
  by_contra ha
  obtain ⟨t,ht,hmax⟩ := exists_max_atom μ ha
  have hprob : ρ (Set.Iic (m*t))<1 := by
    refine lt_of_le_of_ne (prob_le_one) (fun he=>?_); apply (hInf _).ne'
    simpa using (prob_compl_eq_zero_iff (μ:=ρ) measurableSet_Iic).mpr he
  have hle := product_atom_bound ρ μ hn (m*t) (μ {t}) hmax
  rw [← hsm t] at hle
  have hlt : μ {t} * ρ (Set.Iic (m*t)) < μ {t} * 1 := ENNReal.mul_lt_mul_right ht.ne' (measure_ne_top μ {t}) hprob
  exact (lt_irrefl _) (by simpa only [mul_one] using hle.trans_lt hlt)

#print axioms atomless_of_shift_smoothing
end
end KiwiLean.S0012
