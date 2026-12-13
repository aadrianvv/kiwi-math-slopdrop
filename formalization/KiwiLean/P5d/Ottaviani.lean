import KiwiLean.P5d.FirstCrossing
import KiwiLean.P5d.DiscreteBlocks

/-! Maximal excursions of a multidimensional walk. The start and end
indices may change with the crossing time. Only independent increments
and a uniform lower bound for short residual sums are needed. -/
namespace KiwiLean.P5d
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {Ω : Type} {d n i j : ℕ} {X : Ω → ℕ → VectorD d}

def walkDistance (X : Ω → ℕ → VectorD d) (i j : ℕ) (ω : Ω) :=
  dist (walk (X ω) j) (walk (X ω) i)

def excursion (X : Ω → ℕ → VectorD d) (lo : ℕ → ℕ) (a : ℝ) (i : ℕ) :=
  {ω | a < walkDistance X (lo i) i ω}

theorem walkDistance_eq (X : Ω → ℕ → VectorD d) (h : i ≤ j) (ω : Ω) :
    walkDistance X i j ω = ‖∑ k ∈ Ico i j, X ω k‖ := by
  rw [walkDistance,dist_eq_norm,Finset.sum_Ico_eq_sub _ h]
  rfl

theorem walkDistance_measurable [MeasurableSpace Ω] (h : i ≤ j)
    (hX : ∀ k ∈ Ico i j, Measurable (fun ω ↦ X ω k)) :
    Measurable (walkDistance X i j) := by
  have he : walkDistance X i j = fun ω ↦ ‖∑ k ∈ Ico i j, X ω k‖ :=
    funext (walkDistance_eq X h)
  rw [he]
  exact ((Ico i j).measurable_fun_sum (f := fun k ω ↦ X ω k) hX).norm

private theorem past_excursion [MeasurableSpace Ω] {lo : ℕ → ℕ}
    (hlo : ∀ k ≤ i, lo k ≤ k) (hX : ∀ k < i, Measurable (fun ω ↦ X ω k)) (a : ℝ) :
    MeasurableSet (firstHit (excursion X lo a) i) := by
  apply firstHit_measurable
  intro j hj
  exact measurableSet_lt measurable_const (walkDistance_measurable (hlo j hj)
    (fun k hk ↦ hX k ((mem_Ico.mp hk).2.trans_le hj)))

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem independent_residual (hX : Measurable X)
    (hind : iIndepFun (fun k ω ↦ X ω k) μ)
    {lo : ℕ → ℕ} (hlo : ∀ k ≤ i, lo k ≤ k) (hij : i ≤ j) (a b : ℝ) :
    IndepSet (firstHit (excursion X lo a) i) {ω | walkDistance X i j ω ≤ b} μ := by
  let m (k : ℕ) := MeasurableSpace.comap (fun ω ↦ X ω k) inferInstance
  have hm (k : ℕ) : m k ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply k).comp hX).comap_le
  have hd : Disjoint (Set.Iio i) (Set.Ici i) :=
    Set.disjoint_left.mpr (fun k hx hy ↦ not_lt_of_ge (show i ≤ k from hy) hx)
  have he := indep_iSup_of_disjoint hm hind.iIndep hd
  apply he.indepSet_of_measurableSet
  · let _ : MeasurableSpace Ω := ⨆ k ∈ Set.Iio i, m k
    apply past_excursion hlo
    intro k hk
    exact Measurable.of_comap_le (le_iSup₂_of_le k (show k ∈ Set.Iio i from hk) le_rfl)
  · let _ : MeasurableSpace Ω := ⨆ k ∈ Set.Ici i, m k
    apply measurableSet_le _ measurable_const
    apply walkDistance_measurable hij
    intro k hk
    exact Measurable.of_comap_le
      (le_iSup₂_of_le k (show k ∈ Set.Ici i from (mem_Ico.mp hk).1) le_rfl)

/-- One factor two, not one factor per block. The joint endpoint
event is a closed superlevel on the coarse finite-dimensional mesh. -/
theorem ottaviani_walk [IsFiniteMeasure μ] (hX : Measurable X)
    (hind : iIndepFun (fun k ω ↦ X ω k) μ)
    {lo hi : ℕ → ℕ} (hlo : ∀ k ≤ n, lo k ≤ k) (hhi : ∀ k ≤ n, k ≤ hi k)
    (a : ℝ) (hr : ∀ i ≤ n, 1/2 ≤ μ.real {ω | walkDistance X i (hi i) ω ≤ a}) :
    μ.real {ω | ∃ i ≤ n, 2*a < walkDistance X (lo i) i ω} ≤
      2 * μ.real {ω | ∃ i ≤ n, a < walkDistance X (lo i) (hi i) ω} := by
  have hm (k : ℕ) : Measurable (fun ω ↦ X ω k) := (measurable_pi_apply k).comp hX
  refine first_crossing_bound (A := excursion X lo (2*a))
    (B := fun i ↦ {ω | walkDistance X i (hi i) ω ≤ a}) ?_ ?_ ?_ hr ?_
  · intro i hi
    exact measurableSet_lt measurable_const
      (walkDistance_measurable (hlo i hi) (fun k _ ↦ hm k))
  · intro i hi'
    exact measurableSet_le (walkDistance_measurable (hhi i hi') (fun k _ ↦ hm k))
      measurable_const
  · intro i hi'
    exact independent_residual hX hind (fun k hk ↦ hlo k (hk.trans hi')) (hhi i hi') _ _
  · intro i hi' ω hω
    have hc : 2*a < walkDistance X (lo i) i ω := hω.1
    have hg : walkDistance X i (hi i) ω ≤ a := hω.2
    refine ⟨i,hi',?_⟩
    unfold walkDistance at *
    rw [dist_comm] at hg
    linarith only [hc,hg,dist_triangle (walk (X ω) i) (walk (X ω) (hi i))
      (walk (X ω) (lo i))]

#print axioms independent_residual
#print axioms ottaviani_walk
end
end KiwiLean.P5d
