import KiwiLean.S0012.CensorProbability
import KiwiLean.S0012.GeometricCost
import Mathlib.Algebra.Ring.GeomSum

/-! Quantitative probability estimates for the actual polynomial-cap
construction. The truncated first moments only have to tend to 5/2; no
uniform power moment or truncation-rate bound is inserted. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem offspringMean_actual : offspringMean offspring=ENNReal.ofReal baseMean := by
  unfold offspringMean baseMean
  rw [offspring_mean, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

theorem capped_first_moment_convergence (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0≤m)
    (hν : offspringMean ν=ENNReal.ofReal m) :
    (∀ B,cappedMeanReal ν B≤m) ∧ Tendsto (cappedMeanReal ν) atTop (𝓝 m) := by
  let f := fun k : ℕ=>ν {k}*(k:ℝ≥0∞)
  have he : ∑' k,f k = ENNReal.ofReal m := by
    rw [←hν,offspringMean,lintegral_countable']; exact tsum_congr fun k=>mul_comm _ _
  have hs := ENNReal.hasSum_toReal (f:=f) (by rw [he];exact ENNReal.ofReal_ne_top)
  rw [←ENNReal.tsum_toReal_eq (f:=f) (fun k : ℕ=>ENNReal.mul_ne_top (measure_ne_top ν {k}) (by finiteness)),he,ENNReal.toReal_ofReal hm] at hs
  have H (k : ℕ) : (f k).toReal=ν.real {k}*(k:ℝ) := by simp [f,Measure.real,ENNReal.toReal_mul]
  simp only [H] at hs
  refine ⟨?_,?_⟩
  · intro B; rw [←hs.tsum_eq]; exact hs.summable.sum_le_tsum _ (fun k _=>mul_nonneg measureReal_nonneg (Nat.cast_nonneg k))
  · exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem shifted_polynomial_weight (k : ℕ) :
    Tendsto (fun n : ℕ=>((n:ℝ)+2)^k*weight n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 2)
  change Tendsto (fun n : ℕ=>((n+2:ℕ):ℝ)^k*(1/2:ℝ)^(n+2)) atTop (𝓝 0) at h
  simpa only [Nat.cast_add,Nat.cast_ofNat,weight] using h

theorem at_depth_cost (d : ℕ) : (∑ i∈Finset.range (d+1),baseMean^i)≤2*baseMean^d := by
  have H := geom_sum_mul baseMean (d+1);rw [pow_succ] at H
  have hb := pow_nonneg baseMean_pos.le d
  change _≤2*baseMean^d; unfold baseMean at *; linarith

theorem nearMarker_real_cost (n : ℕ) :
    (gw offspring).real {T | nearMarker (markerDegree n) (entropyDepth n) T} ≤ 3*weight n := by
  let B:=entropyDepth n
  let p:=offspring.real {markerDegree n}
  have H := nearMarker_upper offspring (markerDegree n) B
  rw [offspringMean_actual] at H
  have ht (i : ℕ) : ENNReal.ofReal baseMean^i*offspring {markerDegree n} ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  have hR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _=>ht i)) H
  rw [ENNReal.toReal_sum (fun i _=>ht i)] at hR
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal baseMean_pos.le] at hR
  change _≤∑ i∈Finset.range (B+1),baseMean^i*p at hR
  rw [← Finset.sum_mul] at hR
  have hp : 0≤p := measureReal_nonneg
  apply hR.trans
  have h1 := mul_le_mul_of_nonneg_right (at_depth_cost B) hp
  have h2 : baseMean^B*p ≤ (8/7)*weight n := rate_marker_upper n
  nlinarith [weight_pos n]

theorem nearTail_poly (n : ℕ) :
    (polynomialSchedule.nearTail offspring n).toReal ≤ (n:ℝ)^4*(3*weight n) := by
  unfold Schedule.nearTail
  rw [ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
  let A:=Finset.Ioo n (n^4)
  change (∑ j∈A,(gw offspring).real {T | nearMarker (markerDegree j) (entropyDepth j) T})≤_
  calc
    _ ≤ ∑ _j∈A,3*weight n := by
      apply Finset.sum_le_sum;intro j hj
      apply (nearMarker_real_cost j).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := (Finset.mem_Ioo.mp hj).1;omega)
    _ = (A.card:ℝ)*(3*weight n) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (weight_pos n).le)
      have hc : A.card≤n^4 := (Finset.card_le_card (show A⊆Finset.range (n^4) from fun j h=>Finset.mem_range.mpr (Finset.mem_Ioo.mp h).2)).trans_eq (Finset.card_range _)
      exact_mod_cast hc

#print axioms capped_first_moment_convergence
#print axioms nearTail_poly
end
end KiwiLean.S0012
