import KiwiLean.S0003.WindowIntensity

/-! A chart derivative transforms the density by its modulus
of determinant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

abbrev Chart (d : ℕ) := Coord d →L[ℝ] Coord d

variable {d : ℕ}

def jacobian (A : Chart d) := |LinearMap.det A.toLinearMap|

lemma jac_comp (f : Fin d → Form d) (A : Chart d) :
    jac (fun i => (f i).comp A) = jac f * jacobian A := by
  have E : rows (fun i => (f i).comp A) = (rows f).comp A.toLinearMap := by rfl
  rw [jac,E,LinearMap.det_comp,abs_mul,jac,jacobian]

variable {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (F : Θ → Form d)

def chartForms (A : Chart d) := fun θ => (F θ).comp A

theorem chart_density (A : Chart d) (β : ℝ) :
    cellDensity ν (chartForms F A) β = cellDensity ν F β * jacobian A := by
  unfold cellDensity detMean chartForms
  simp_rw [jac_comp]
  rw [integral_mul_const,mul_assoc]

variable [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [IsProbabilityMeasure ν] [Measure.IsOpenPosMeasure ν]

theorem density_pos (C : Continuous F)
    (b : ∃ t : Fin d → Θ, jac (fun i => F (t i)) ≠ 0) {β : ℝ} (p : 0 < β) :
    0 < cellDensity ν F β := by
  unfold cellDensity detMean iid
  apply mul_pos (by positivity)
  have H : Continuous (fun t : Fin d → Θ => jac (fun i => F (t i))) :=
    jac_cont fun i _ => (C.comp (continuous_apply i)).clm_apply continuous_const
  obtain ⟨t,h⟩ := b
  exact H.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _) h

end Arrangement
end KiwiLean.S0003
