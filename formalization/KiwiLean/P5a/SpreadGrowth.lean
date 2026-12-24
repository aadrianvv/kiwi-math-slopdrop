import KiwiLean.P5a.SpreadBasis

/-! Growth of the forest score under a separate cap at each level. -/
namespace KiwiLean.P5a.Forest.Spread
open MeasureTheory Real Filter
open scoped ENNReal
noncomputable section

def packedMean (B a m : ℕ) :=
  ∫ f, (best B a f : ℝ) ∂(forestLaw (treeLaw a) m).toMeasure

theorem packed_eq (B a m : ℕ) : ENNReal.ofReal (packedMean B a m) = meanBest B a m := by
  let p := forestLaw (treeLaw a) m
  have hi : Integrable (fun f ↦ (best B a f : ℝ)) p.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      ((B*a:ℕ):ℝ) (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast upper B a f
  rw [packedMean,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _),lintegral_countable',meanBest,massSum]
  refine tsum_congr fun f ↦ ?_
  rw [ENNReal.ofReal_natCast,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f),
    mul_comm]

theorem packed_baseline {B a m : ℕ} (hB : 2 ≤ B) (ha : 0 < a)
    (hm : (m:ℝ) ≤ B*(a:ℝ)) : (m:ℝ) ≤ (packedPay B).average a m := by
  have hb : 0 < B := by omega
  have hp := (base_bounds hB ha).1.le
  have hh := baseline hB a m
  rw [← packed_eq] at hh
  have hr := ENNReal.toReal_mono (by finiteness) hh
  have hn : 0 ≤ packedMean B a m := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hn,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hp] at hr
  have hu := half ((B:ℝ)*a) (by positivity) hp rfl hm
  change _ ≤ ∫ f, 2 * (best B a f : ℝ) ∂(forestLaw (treeLaw a) m).toMeasure
  rw [integral_const_mul]
  change _ ≤ 2 * packedMean B a m
  linarith only [hu,hr]

theorem packed_growth :
    ∃ b : ℕ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ B : ℕ, 2 ≤ B → 2 * (log ((2:ℝ)^N)) ^ (3/2:ℝ) ≤ B →
        c * (log ((2:ℝ)^N)) ^ (3/2:ℝ) * (2:ℝ)^N ≤ packedMean B (2^N) (b*2^N) := by
  obtain ⟨b,hb,c,hc,h⟩ := multiscale
  refine ⟨b,hb,c/2,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro B hB hm
  have hh := hN (packedPay B) (fun a m ha hma ↦ packed_baseline hB ha
    (hma.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)).trans_eq (mul_comm _ _))))
  have he (a m : ℕ) : (packedPay B).average a m = 2 * packedMean B a m :=
    integral_const_mul _ _
  rw [he] at hh
  linarith only [hh]

#print axioms packed_growth
end
end KiwiLean.P5a.Forest.Spread