import KiwiLean.R007.RateSelection

/-! # A lower transfer from sides with a positive conditional area price -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal Classical Topology

theorem side_sum (q : Tilt) : HasSum (fun d => (sideLaw q).real {d}) 1 := by
    simp_rw [sideLaw_atom]
    have h := (sideWeight_summable q).hasSum.div_const (normalizer q)
    simpa only [show (∑' d, sideWeight q d) / normalizer q = 1 from
      div_self (KiwiLean.R007.normalizer_pos q).ne'] using h

theorem selected_sum (q : Tilt) (n : ℕ) (H : DurfeeCode → Prop) :
    HasSum (fun d => (sideLaw q).real {d} * (pairLaw q d).real
      {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n}) ((boltzLaw q).real (selected n H)) := by
  let E := selected n H
  let F (d : ℕ) := {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n}
  have Z (d : ℕ) : atSide q d E = (pairLaw q d) (F d) := by
    rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete];rfl
  have ht (d : ℕ) : ENNReal.ofReal (sideWeight q d)*(atSide q d E) ≠ ∞ := by
    rw [Z];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have he : (boltzLaw q).real E = ∑' d : ℕ, (sideLaw q).real {d} * (pairLaw q d).real (F d) := by
    change (boltzLaw q E).toReal = _
    rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight,Measure.sum_apply _ MeasurableSet.of_discrete]
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (KiwiLean.R007.normalizer_pos _).le]
    rw [ENNReal.tsum_toReal_eq ht,←tsum_mul_left]
    apply tsum_congr;intro d
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sideWeight_pos _ _).le,Z,sideLaw_atom]
    change _ = _*((pairLaw q d) (F d)).toReal
    ring
  have hs := side_sum q
  have hj : Summable (fun d => (sideLaw q).real {d} * (pairLaw q d).real (F d)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hs.summable
  rw [he]
  exact hj.hasSum

theorem lower_mixture {n : ℕ} (H : DurfeeCode → Prop) {A c : ℝ} (ha : 0 ≤ A) (hc : 0 < c)
    (ht : 2*c ≤ originalScale n * (boltzLaw (originalTilt n)).real (atArea n))
    (h : ∀ d, c ≤ fibreWeight n d →
      A * (pairLaw (originalTilt n) d).real (sizeFiber n d) ≤
        (pairLaw (originalTilt n) d).real {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n}) :
    A/2 ≤ fraction n H := by
  let q := originalTilt n
  let S := originalScale n
  have hp : 0 < S := scale_pos_of_integer _
  have hs := side_sum q
  have hf : HasSum (fun d => (sideLaw q).real {d} * (pairLaw q d).real (sizeFiber n d))
      ((boltzLaw q).real (atArea n)) := by
    rw [original_side_size_mixture]
    exact (Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hs.summable).hasSum
  have hg := selected_sum q n H
  have hj : A*(S*(boltzLaw q).real (atArea n)-c*1) ≤ S*(boltzLaw q).real (selected n H) := by
    apply hasSum_le _ (((hf.mul_left S).sub (hs.mul_left c)).mul_left A) (hg.mul_left S)
    intro d
    let w := (sideLaw q).real {d}
    let f := (pairLaw q d).real (sizeFiber n d)
    let g := (pairLaw q d).real {v | H ⟨d,v⟩ ∧ sizeOfArrays d v = n}
    have hw : 0 ≤ w := measureReal_nonneg
    have hu : A*(S*f-c) ≤ S*g := by
      by_cases hh : c ≤ S*f
      · have ht' : A*f ≤ g := h d hh
        nlinarith only [mul_le_mul_of_nonneg_left ht' hp.le,mul_nonneg ha hc.le]
      exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (le_of_not_ge hh))).trans
        (mul_nonneg hp.le measureReal_nonneg)
    change A*(S*(w*f)-c*w) ≤ S*(w*g)
    linarith only [mul_le_mul_of_nonneg_left hu hw]
  rw [selected_mass] at hj
  change 2*c ≤ S*(boltzLaw q).real (atArea n) at ht
  apply le_of_mul_le_mul_right _ (show 0 < S*(boltzLaw q).real (atArea n) by linarith)
  nlinarith only [hj,mul_le_mul_of_nonneg_left ht ha]

def reservePrice := normalizerPrice / 4

theorem reserve_pos : 0 < reservePrice := div_pos SideCLT.normalizer_pos (by norm_num)

theorem reserve_large :
    ∀ᶠ n : ℕ in atTop, 2*reservePrice ≤ originalScale n * (boltzLaw (originalTilt n)).real (atArea n) := by
  apply original_exact_size_price.eventually
  exact le_mem_nhds (by unfold reservePrice; linarith [SideCLT.normalizer_pos])

#print axioms lower_mixture
end KiwiLean.R007.Switch.Low
