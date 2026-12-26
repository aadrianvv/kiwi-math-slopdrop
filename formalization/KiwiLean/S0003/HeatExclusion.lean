import KiwiLean.S0003.HeatPath
import KiwiLean.S0003.HeatArrival

/-! Initial hitting control uniformly over the target family.
The argument uses no stopping-time input. For points initially
at distance at least √r, the first-unit hitting probability is
bounded by a constant times √(r^β), where β = d − 2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

def exitCoeff (β : ℕ) (A B b : ℝ) :=
  hitCoeff β (1 / (2*(1+momentCoeff (β+2) A B b))) (A*B*3^(β+2)) (b/4)

variable {M Ω : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ → M}
    {ν : Measure M} [IsFiniteMeasure ν] {x : M} {β : ℕ} {A B b : ℝ}
    (W : HeatPath μ X ν x β A B b) {r ρ : ℝ}

include W

theorem HeatPath.first_hit [IsFiniteMeasure μ] (rp : 0 < r) (small : r ≤ 1/36)
    (ρr : ρ ≤ r) {z : M} (far : √r ≤ dist x z) :
    μ.real (vacancy X 1 ρ z)ᶜ ≤ exitCoeff β A B b * √(r^β) := by
  let H := momentCoeff (β+2) A B b
  let c := 1 / (2*(1+H))
  have an := W.heat_nn
  have Bn := W.volume_nn
  have bp := W.exponent
  have hn : 0 ≤ H := moment_nonneg _ an Bn
  have cp : 0 < c := by unfold c; positivity
  have cr : c*r^2 ≤ 1 := by
    have cl : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(1+H))).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right cl (sq_nonneg r)).trans (by nlinarith)
  have ch : H*c ≤ 1/2 := by
    unfold c
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*(1+H))]
    linarith
  refine unit_hit rp cp cr hn ch (by positivity : 0 ≤ A*B*3^(β+2)) (by positivity : 0 < b/4)
    W.dim W.path ?_ (W.increments z r) ?_ ρr
  · intro t
    exact (continuous_id.dist (continuous_const (y := z))).measurable.comp (W.meas t)
  intro t ht
  change μ.real {ω | X ω t ∈ Metric.ball z (3*r)} ≤ _
  rw [W.initial _ ht _ Metric.isOpen_ball.measurableSet]
  exact heat_arrival an bp.le ht.1 rp small x z far (W.vol z) (W.heat _ ht x)

theorem HeatPath.one_unit [IsProbabilityMeasure μ] (rp : 0 < r) (small : r ≤ 1/36)
    (ρr : ρ ≤ r) {ι : Type*} {s : Finset ι} {z : ι → M}
    (far : ∀ i ∈ s, √r ≤ dist x (z i)) :
    |μ.real (⋂ i ∈ s, vacancy X 1 ρ (z i)) - 1| ≤
      (s.card * exitCoeff β A B b) * √(r^β) := by
  let E := ⋂ i ∈ s, vacancy X 1 ρ (z i)
  let U := ⋃ i ∈ s, (vacancy X 1 ρ (z i))ᶜ
  have H : univ ⊆ E ∪ U := by
    intro ω _
    by_cases h : ω ∈ E
    · exact Or.inl h
    simp only [E,mem_iInter,not_forall] at h
    obtain ⟨i,hi,e⟩ := h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,e⟩)
  have L := (measureReal_mono (μ := μ) H).trans (measureReal_union_le E U)
  rw [probReal_univ] at L
  rw [abs_of_nonpos (sub_nonpos.mpr measureReal_le_one)]
  refine le_trans (b := μ.real U) (by change -(μ.real E - 1) ≤ _; linarith) ?_
  have S := (measureReal_biUnion_finset_le (μ := μ) s
    (fun i => (vacancy X 1 ρ (z i))ᶜ)).trans (Finset.sum_le_sum
      (fun i hi => W.first_hit rp small ρr (far i hi)))
  rwa [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at S

end Rayleigh
end KiwiLean.S0003
