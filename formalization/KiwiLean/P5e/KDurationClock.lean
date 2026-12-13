import KiwiLean.P5e.KDurationTail
import KiwiLean.P5e.RestartDExit

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d RestartD
open scoped NNReal ENNReal Topology
noncomputable section

variable {d : ℕ} {B : ProbabilityMeasure (Piece d)} {F : Set (VectorD d)} {p η : ℝ}

def elapsed (F : Set (VectorD d)) (i : ℕ) (x : Path d) : ℝ := (parts (hit F) i x).1

theorem clock_real (F : Set (VectorD d)) (k : ℕ) (x : Path d) :
    (clock (hit F) x k:ℝ) = ∑ i ∈ Finset.range k, elapsed F i x := by
  simp only [clock,elapsed,NNReal.coe_sum]

theorem clock_tail (hg : Renewals B F p) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ C > (0:ℝ), ∀ A : ℝ, 1 ≤ A → ∀ k : ℕ, 0 < k →
      (Law B).real {x | A*(k:ℝ)^(2/p) < (clock (hit F) x k:ℝ)} ≤ C/A^(p/2) := by
  obtain ⟨_,_,C,_,hb⟩ := hg.tail
  let D := max 1 C
  have hc : 1 ≤ D := le_max_left _ _
  have hm (i : ℕ) : Measurable (elapsed F i) :=
    measurable_coe_nnreal_real.comp (parts_meas hg.stop i).fst
  have hi (i : ℕ) : IdentDistrib (elapsed F 0) (elapsed F i) (Law B) (Law B) :=
    (hg.law i).symm.comp (show Measurable (fun z : Stopped d => (z.1:ℝ)) from
      measurable_coe_nnreal_real.comp measurable_fst)
  have he (i : ℕ) (u : ℝ) (hu : 1 ≤ u) :
      u^(p/2) * (Law B).real {x | u < elapsed F i x} ≤ D := by
    have hh := (hi i).measure_mem_eq
      (show MeasurableSet {y : ℝ | u < y} from measurableSet_lt measurable_const measurable_id)
    have hh' : (Law B).real {x | u < (hit F x).toReal} =
        (Law B).real {x | u < elapsed F i x} := congrArg ENNReal.toReal hh
    rw [← hh']
    exact (hb _ hu).2.trans (le_max_right _ _)
  have hd := zero_lt_one.trans_le hc
  refine ⟨4*D,by positivity,fun A hA k hk => ?_⟩
  simp only [clock_real]
  exact duration_tail hm (fun i x => (parts (hit F) i x).1.property) hp hp' hc he hA hk

theorem clock_horizon (hg : Renewals B F p) (hp : 0 < p) (hp' : p ≤ 1) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, 0 < k →
      (Law B).real {x | A*(k:ℝ)^(2/p) < (clock (hit F) x k:ℝ)} ≤ η := by
  obtain ⟨C,_,hb⟩ := clock_tail hg hp hp'
  obtain ⟨A,hA,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by positivity : 0 < p/2)).eventually
      (eventually_ge_atTop (C/η)))).exists
  have ha := zero_lt_one.trans_le hA
  refine ⟨A,hA,fun k hk => (hb A hA k hk).trans ?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hη).mp h

#print axioms clock_horizon

end
end KiwiLean.P5e.KBonus
