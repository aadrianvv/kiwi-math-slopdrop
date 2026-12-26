import KiwiLean.S0003.FixedNormals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-! Averaging the Jacobian over independent directions gives
the leading term in the expected number of cells meeting the window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {α Θ : Type*} [Fintype α] {d : ℕ}

lemma jac_cont {Y : Type*} [TopologicalSpace Y] {F : Y → Fin d → Form d}
    (c : ∀ i x, Continuous (fun y => F y i x)) : Continuous (fun y => jac (F y)) := by
  simp only [jac,←LinearMap.det_toMatrix']
  apply Continuous.abs
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [LinearMap.toMatrix'_apply]
  exact c i _

variable [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (F : Θ → Form d)

def detMean := ∫ t : Fin d → Θ, jac (fun i => F (t i)) ∂iid (Fin d) ν

variable (c : ∀ x, Continuous (fun t => F t x))
include c

lemma contribution_integrable (t : Finset α) (h : t.card = d) :
    Integrable (fun θ : α → Θ => contribution (fun i => F (θ i)) t) (iid α ν) := by
  have C : Continuous (fun θ : α → Θ => contribution (fun i => F (θ i)) t) := by
    simp only [contribution,dite_eq_left h]
    exact jac_cont fun i x => (c x).comp (continuous_apply _)
  exact integrableOn_univ.mp (C.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

omit [CompactSpace Θ] in
lemma contribution_mean (t : Finset α) (h : t.card = d) :
    (∫ θ : α → Θ, contribution (fun i => F (θ i)) t ∂iid α ν) = detMean ν F := by
  let e (i : Fin d) : α := enumerate t h i
  let J (θ : Fin d → Θ) := jac (fun i => F (θ i))
  have C : Continuous J := jac_cont fun i x => (c x).comp (continuous_apply _)
  have L := subfamily ν (show Function.Injective e from
    Subtype.val_injective.comp (enumerate t h).injective)
  unfold detMean
  rw [←L.map_eq,integral_map L.measurable.aemeasurable C.aestronglyMeasurable]
  simp only [contribution,dite_eq_left h,e,J]

lemma jac_integrable (s : Finset α) :
    Integrable (fun θ : α → Θ => jacSum (fun i => F (θ i)) s) (iid α ν) := by
  unfold jacSum
  exact integrable_finsetSum _ fun t ht => contribution_integrable ν F c t
    (Finset.mem_powersetCard.mp ht).2

lemma jac_mean (s : Finset α) :
    (∫ θ : α → Θ, jacSum (fun i => F (θ i)) s ∂iid α ν) =
      s.card.choose d * detMean ν F := by
  unfold jacSum
  rw [integral_finsetSum _ (fun t ht => contribution_integrable ν F c t
    (Finset.mem_powersetCard.mp ht).2)]
  calc
    _ = ∑ _t ∈ s.powersetCard d, detMean ν F := Finset.sum_congr rfl fun t ht =>
      contribution_mean ν F c t (Finset.mem_powersetCard.mp ht).2
    _ = _ := by rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]

end Arrangement
end KiwiLean.S0003
