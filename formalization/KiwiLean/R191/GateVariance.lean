import KiwiLean.R191.GateBounds
import KiwiLean.R191.CapTests

/-!
# R191: lower variance from a uniform local gate construction

The result is uniform over all bodies and all measurable statistics of the
unordered sample. Besides the geometric cover, the only local hypotheses
are disjoint cells of the stated masses and the deterministic face gap on
their occupancy event. All probability, normalization and cross terms are
estimated here or in the imported modules.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KiwiLean.R191

/-- A reusable lower bound. The threshold and the multiplier depend on d
and the cell-size constant β, not on the number, shapes or overlaps of
the covering caps. -/
theorem variance_lower_of_gate_tests {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {K : Set (Ambient d)}, IsCompact K → Convex ℝ K → volume K = 1 →
      ∀ {l : ℕ} {C : Fin l → Set (Ambient d)},
        (∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal (2/((m:ℝ)+1)))) →
        wetPart volume K (1/((m:ℝ)+1)) ⊆ ⋃ i, C i →
      ∀ {F : Set (Ambient d) → ℝ}, Regular F (m+1) →
      ∀ P : ∀ i, GatePack (volume.restrict K) (C i) d (β/((m:ℝ)+1)),
        (∀ i, (P i).Gap F m) →
        c * ((m:ℝ)+1) * wetVolume K (1/((m:ℝ)+1)) ≤
          variance (sample F (m+1)) (iid (volume.restrict K) (m+1)) := by
  obtain ⟨p,hp,hscale⟩ := GatePack.gate_probability_scale d hb
  have ht := testFactor_pos d
  refine ⟨(β*p)^2 / testFactor d,by positivity,?_⟩
  filter_upwards [hscale,eventually_ge_atTop 2] with m hm hm'
  intro K hK hc hvol l C hC hcover F hF P hgap
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hu : 0 < β/((m:ℝ)+1) := by positivity
  have hmass (i : Fin l) : (volume.restrict K).real (C i) ≤ 2/((m:ℝ)+1) := by
    rw [measureReal_restrict_apply' hK.measurableSet,
      Set.inter_eq_left.mpr (smallCaps_subset (hC i)),Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC i).1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hcap (i : Fin l) : (volume.restrict K).real (C i) < 1 := by
    refine (hmass i).trans_lt ((div_lt_one (by positivity)).mpr ?_)
    linarith [show 2 ≤ (m:ℝ) by exact_mod_cast hm']
  refine variance_lower_of_cap_tests (H := fun i => (P i).test m)
    (by omega) hK hc hvol (by simp) (by positivity : 0 ≤ β*p) hC hcover
    (hF.sample_memLp _) (fun i => (P i).test_memLp hu m) ?_
    (fun i j => (P i).test_pair (P j) hu m (hcap j))
  intro i
  refine le_trans ?_ ((P i).test_response hu hF (hgap i))
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
  exact mul_le_mul_of_nonneg_left
    ((hm _ (hmass i)).trans ((P i).occupied_lower hu.le)) hb.le

end KiwiLean.R191
