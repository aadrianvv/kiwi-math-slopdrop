import KiwiLean.R404.ReservoirRecordUniformAssembly
import KiwiLean.R404.Dec23PhaseCentering
import KiwiLean.R404.TriangularShell
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The exact one-reservoir Fourier bounds of §7 have precisely the
normalizations needed by a §9 good record. Centering changes no norm,
and the retained stretched-exponential function is integrable. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

def recordDecay (a D : ℝ) (u : ℝ) : ℝ :=
  D*Real.exp (-a*|u|^(1/volumeExponent))

theorem integrable_recordDecay {a : ℝ} (ha : 0 < a) (D : ℝ) :
    Integrable (recordDecay a D) volume := by
  let f (u : ℝ) := Real.exp (-a*u^(1/volumeExponent))
  have hf : IntegrableOn f (Ioi 0) := by
    simpa [f] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1/volumeExponent) (s := 0) (b := a) (by norm_num)
      (one_div_pos.mpr volumeExponent_pos) ha)
  have hp : IntegrableOn (fun u => f |u|) (Ioi 0) :=
    hf.congr_fun (fun u hu => by rw [abs_of_pos (mem_Ioi.mp hu)]) measurableSet_Ioi
  have hn : IntegrableOn (fun u => f |u|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun u : ℝ => -u :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hp
  have hall := hn.union hp
  rw [Iic_union_Ioi, IntegrableOn, Measure.restrict_univ] at hall
  exact hall.const_mul D

def ordinaryRecordRow {k : ℕ} {A B a D L : ℝ} {δ : ℝ≥0∞}
    (hD : 1 ≤ D) (_ha : 0 < a) (hL : 0 < L) (hπ : 1 ≤ Real.pi*L)
    (n W : ℕ) (hW : W ≤ n)
    (P : Fin (k+1) → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    (hTail : ∀ i, i ≠ 0 → δ ≤ P i {j : ℕ | 4*A*L ≤ (j:ℝ)})
    (hInt : ∀ i, Integrable (fun j : ℕ => ((j:ℝ)/L)^4) (P i))
    (hBudget : (∑ i, ∫ j : ℕ, ((j:ℝ)/L)^4 ∂P i) ≤ B*((k:ℝ)+1))
    (hStart : (W:ℝ) + L*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (n:ℝ))
    (hEnd : (n:ℝ) ≤ 2*(A*L)*(k:ℝ))
    (hCF : ∀ i u, |u| ≤ Real.pi*L →
      ‖∫ j, latticePhase (u/L) j ∂P i‖ ≤ 1-a*min (u^2) 1 ∧
        ‖∫ j, latticePhase (u/L) j ∂P i‖ ≤ recordDecay a D u) :
    ReservoirRecordRow k A B a (min a 1) δ (recordDecay a D) where
  scale := L
  scale_pos := hL
  window_one := hπ
  target := n
  exterior := W
  exterior_le := hW
  law := P
  probabilities := fun _ => inferInstance
  tail_lower := hTail
  fourth_int := hInt
  fourth_sum := hBudget
  lower_bracket := hStart
  upper_bracket := hEnd
  near := by
    intro i u c hu
    rw [norm_centeredPhaseMean_eq_latticePhase]
    have hsq : u^2 ≤ 1 := by
      simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa only [min_eq_left hsq] using (hCF i u (hu.trans hπ)).1
  far := by
    intro i u c _ hi hu
    rw [norm_centeredPhaseMean_eq_latticePhase]
    have hsq : 1 ≤ u^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) hi 2
      simpa only [one_pow,sq_abs] using hh
    have H := (hCF i u hu).1
    rw [min_eq_right hsq,mul_one] at H
    exact H.trans (sub_le_sub_left (min_le_left _ _) _)
  retained := by
    intro u c _ hu
    rw [norm_centeredPhaseMean_eq_latticePhase, Real.norm_of_nonneg]
    · exact (hCF 0 u hu).2
    · exact mul_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans hD) (Real.exp_pos _).le

#print axioms ordinaryRecordRow
#print axioms integrable_recordDecay
end KiwiLean.R404.Triangular
