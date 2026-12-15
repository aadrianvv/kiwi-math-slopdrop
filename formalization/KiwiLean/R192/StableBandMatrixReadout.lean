import KiwiLean.R192.PooledBandMatrixLaw
import KiwiLean.R192.StableMatrixLaplace

/-!
# R192: the same literal rank-one matrix readout on both band samples

A real signed series is a measurable function of its terms:
use its positive and negative ENNReal sums, taking the difference
when both are finite and zero otherwise, exactly as real `tsum`.
This makes the actual coordinatewise rank-one matrix readout
available to the exact equal-law coupling, without assuming
measurability of a generic infinite real sum.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R192.StableBandMatrixReadout

open FiniteMarkedThinning StableMatrixLaplace StableBandCoupling PooledBandMatrixLaw

private theorem measurable_real_tsum {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (Xm : ∀ i, Measurable (X i)) :
    Measurable (fun ω => ∑' i, X i ω) := by
  classical
  let p (ω : Ω) (i : ι) := max 0 (X i ω)
  let n (ω : Ω) (i : ι) := max 0 (-(X i ω))
  let P (ω : Ω) := ∑' i, ENNReal.ofReal (p ω i)
  let N (ω : Ω) := ∑' i, ENNReal.ofReal (n ω i)
  have pp (ω : Ω) (i : ι) : 0 ≤ p ω i := le_max_left _ _
  have nn (ω : Ω) (i : ι) : 0 ≤ n ω i := le_max_left _ _
  have dec (ω : Ω) (i : ι) : X i ω = p ω i - n ω i := by
    unfold p n
    by_cases h : 0 ≤ X i ω
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · have hn := le_of_not_ge h
      simp [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn)]
  have pm : Measurable P := by
    unfold P
    conv =>
      enter [1,ω]
      rw [ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup (fun s : Finset ι =>
      Finset.measurable_sum s (fun i _ => (measurable_const.max (Xm i)).ennreal_ofReal))
  have nm : Measurable N := by
    unfold N
    conv =>
      enter [1,ω]
      rw [ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup (fun s : Finset ι =>
      Finset.measurable_sum s (fun i _ => (measurable_const.max (Xm i).neg).ennreal_ofReal))
  let good : Set Ω := {ω | P ω ≠ ∞ ∧ N ω ≠ ∞}
  have gm : MeasurableSet good := ((pm.eq_const ∞).setOf.compl).inter ((nm.eq_const ∞).setOf.compl)
  have rep (ω : Ω) : (∑' i, X i ω) =
      if ω ∈ good then (P ω).toReal - (N ω).toReal else 0 := by
    by_cases h : ω ∈ good
    · rw [ite_eq_left h]
      have hp : Summable (p ω) := by
        simpa only [ENNReal.toReal_ofReal (pp ω _)] using (ENNReal.summable_toReal h.1)
      have hn : Summable (n ω) := by
        simpa only [ENNReal.toReal_ofReal (nn ω _)] using (ENNReal.summable_toReal h.2)
      calc
        _ = ∑' i, (p ω i - n ω i) := tsum_congr (dec ω)
        _ = (∑' i, p ω i) - (∑' i, n ω i) := hp.tsum_sub hn
        _ = _ := by
          unfold P N
          rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
            ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
          simp only [ENNReal.toReal_ofReal (pp ω _), ENNReal.toReal_ofReal (nn ω _)]
    · rw [ite_eq_right h]
      apply tsum_eq_zero_of_not_summable
      intro sum
      have hp : Summable (p ω) := sum.abs.of_nonneg_of_le (pp ω) (fun i =>
        max_le (abs_nonneg _) (le_abs_self _))
      have hn : Summable (n ω) := sum.abs.of_nonneg_of_le (nn ω) (fun i =>
        max_le (abs_nonneg _) (neg_le_abs _))
      apply h
      change P ω ≠ ∞ ∧ N ω ≠ ∞
      unfold P N
      rw [← ENNReal.ofReal_tsum_of_nonneg (pp ω) hp, ← ENNReal.ofReal_tsum_of_nonneg (nn ω) hn]
      exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  simp_rw [rep]
  exact (pm.ennreal_toReal.sub nm.ennreal_toReal).ite gm measurable_const

variable {E : Type*} [MeasurableSpace E]

private theorem measurable_sampleSum {g : E → ℝ} (gm : Measurable g) :
    Measurable (fun x : Sample E => ∑ j : Fin x.1, g (x.2 j)) := by
  intro S hS
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (@Sigma.mk ℕ (fun k : ℕ => Fin k → E) n) _] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  exact (Finset.measurable_sum Finset.univ (fun j : Fin n => fun _ =>
    gm.comp (measurable_pi_apply j))) hS

variable {A ι : Type*} [MeasurableSpace A]

/-- The same rank-one formula as in Eq. (1), summed over actual
counted finite tuples in each integer-indexed band. -/
noncomputable def bandMatrix (direction : A → ι → ℝ) (z : ℤ → Sample (ℝ × A)) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => ∑' k : ℤ, ∑ l : Fin (z k).1, rankOne direction ((z k).2 l) i j)

theorem measurable_bandMatrix_entries (direction : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => direction u i)) :
    Measurable (fun z i j => bandMatrix direction z i j) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  let weight (x : ℝ × A) := rankOne direction x i j
  have weightMeas : Measurable weight :=
    ((dm i).comp measurable_snd).mul ((dm j).comp measurable_snd) |>.mul
      (PositiveStableLaw.measurable_mark.comp measurable_fst)
  exact measurable_real_tsum (fun (k : ℤ) (z : ℤ → Sample (ℝ × A)) =>
    ∑ l : Fin (z k).1, weight ((z k).2 l))
    (fun k => (measurable_sampleSum weightMeas).comp (measurable_pi_apply k))

/-- Exact product law of the literal matrix entries of the two
original-sized states obtained from the same anchored cloud. -/
theorem pooledBand_matrix_iid [Nonempty A] (ν : Measure A) [IsFiniteMeasure ν]
    (α : ℝ) {r : ℝ} (hr : 0 < r) (direction : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => direction u i)) :
    let f := fun z i j => bandMatrix direction z i j
    (pooledWithLabels ν α hr).map (Prod.map f f ∘ splitAndUndo hr) =
      ((bandArrayLaw ν α hr).map f).prod ((bandArrayLaw ν α hr).map f) :=
  pooledBand_readout_copies ν α hr (measurable_bandMatrix_entries direction dm)

end KiwiLean.R192.StableBandMatrixReadout
