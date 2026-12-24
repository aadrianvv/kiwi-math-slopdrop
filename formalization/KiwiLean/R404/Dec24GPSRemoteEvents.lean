import KiwiLean.R398.CellDisintegration
import Mathlib.MeasureTheory.Measure.Real

/-! A uniform conditional comparison on positive-mass exterior colour
records yields an error *proportional to the probability of the remote
event*, with no factor for the number of records. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R398
open scoped ENNReal BigOperators Classical

theorem finite_remote_event_price {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H E : Set Ω} (mH : MeasurableSet H)
    (mE : MeasurableSet E) (sub : H ⊆ E) (A : I → Set Ω) (mA : ∀ i, MeasurableSet (A i))
    (disj : Pairwise (fun i j => Disjoint (A i) (A j))) {c ε : ℝ}
    (price : ∀ i, μ (E∩A i) ≠ 0 → |(μ[|E∩A i]).real H-c|≤ε) :
    |μ.real (H∩⋃i,A i)-c*μ.real (E∩⋃i,A i)|≤ε*μ.real (E∩⋃i,A i) := by
  have split (S : Set Ω) (mS : MeasurableSet S) :
      μ.real (S∩⋃i,A i)=∑i,μ.real (S∩A i) := by
    rw [Set.inter_iUnion]
    exact measureReal_iUnion_fintype (fun _ _ h => (disj h).mono inter_subset_right inter_subset_right)
      (fun i => mS.inter (mA i))
  have each (i : I) : |μ.real (H∩A i)-c*μ.real (E∩A i)|≤ε*μ.real (E∩A i) := by
    have Hs : H ∩ (E ∩ A i)=H∩A i := by
      ext w
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,sub h.1,h.2⟩⟩
    have eq := congrArg (fun m : Measure Ω => m.real H) (mass_cond_eq_restrict μ (E∩A i))
    change (μ (E∩A i) • (μ[|E∩A i])).real H = (μ.restrict (E∩A i)).real H at eq
    rw [measureReal_ennreal_smul_apply,measureReal_restrict_apply mH,Hs] at eq
    change μ.real (E∩A i) * (μ[|E∩A i]).real H = μ.real (H∩A i) at eq
    rw [←eq,mul_comm c,←mul_sub,abs_mul,abs_of_nonneg measureReal_nonneg,mul_comm ε]
    by_cases hz : μ (E∩A i)=0
    · simp [measureReal_def,hz]
    · exact mul_le_mul_of_nonneg_left (price i hz) measureReal_nonneg
  rw [split H mH,split E mE,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => each i))

#print axioms finite_remote_event_price
end KiwiLean.R404.GPSOccupation
end
