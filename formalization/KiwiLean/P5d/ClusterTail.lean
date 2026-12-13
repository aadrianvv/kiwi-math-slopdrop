import KiwiLean.P5d.ClusterLaw

/-! No strong Markov property is needed for planar occupation.
Every long cluster has many valid cuts, so deterministic independence
and summing indicators give an exponentially decaying tail. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N d L u : ℕ} {D : ℝ} {X : Ω → ℕ → VectorD d}

theorem measure_of_many {A : Set Ω} {U : ℕ → Set Ω} (ha : MeasurableSet A)
    (hu : ∀ i < N, MeasurableSet (U i))
    (h : ∀ ω ∈ A, u ≤ ((range N).filter (fun i ↦ ω ∈ U i)).card) :
    (u:ℝ) * μ.real A ≤ ∑ i ∈ range N, μ.real (U i) := by
  let f (i : ℕ) := (U i).indicator (fun _ ↦ (1:ℝ))
  have hi (i : ℕ) (h : i ∈ range N) : Integrable (f i) μ :=
    (integrable_const _).indicator (hu i (mem_range.mp h))
  have hm : A.indicator (fun _ ↦ (u:ℝ)) ≤ fun ω ↦ ∑ i ∈ range N, f i ω := by
    intro ω
    have he : (∑ i ∈ range N, f i ω) = (((range N).filter (fun i ↦ ω ∈ U i)).card:ℝ) := by
      simp only [f,Set.indicator]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change A.indicator (fun _ ↦ (u:ℝ)) ω ≤ ∑ i ∈ range N, f i ω
    rw [he]
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw]
      exact Nat.cast_le.mpr (h ω hw)
    · rw [Set.indicator_of_notMem hw]
      exact Nat.cast_nonneg _
  have hb := integral_mono ((integrable_const _).indicator ha) (integrable_finsetSum _ hi) hm
  rw [integral_indicator_const _ ha,smul_eq_mul,mul_comm,integral_finsetSum _ hi] at hb
  refine hb.trans_eq (sum_congr rfl fun i h ↦ ?_)
  unfold f
  rw [integral_indicator_const _ (hu i (mem_range.mp h)),smul_eq_mul,mul_one]

def returnMass (N : ℕ) (D : ℝ) (X : Ω → ℕ → VectorD d) (μ : Measure Ω) :=
  ∑ i ∈ range N, μ.real {ω | dist (walk (X ω) i) 0 ≤ D}

theorem WordIID.cluster_step (h : WordIID X μ N) (D : ℝ) (L u : ℕ) :
    (u:ℝ) * μ.real {ω | Cluster N D (L+u) (X ω)} ≤
      returnMass N D X μ * μ.real {ω | Cluster N D L (X ω)} := by
  let A (i : ℕ) := {ω | dist (walk (X ω) i) 0 ≤ D}
  let C (i : ℕ) := {ω | Cluster (N-i) D L (shiftWord i (X ω))}
  have hm (i : ℕ) (_ : i < N) : MeasurableSet (A i ∩ C i) := by
    have hw := (vector_walk_measurable i).comp h.measurable
    exact (measurableSet_le (hw.dist measurable_const) measurable_const).inter
      (cluster_measurable (fun ω ↦ shiftWord i (X ω)) D L
        (fun j _ ↦ (measurable_pi_apply (i+j)).comp h.measurable))
  have hb := measure_of_many (μ := μ) (N := N) (u := u) (U := fun i ↦ A i ∩ C i)
    (cluster_measurable (N := N) X D (L+u) (fun j _ ↦ (measurable_pi_apply j).comp h.measurable))
    hm (fun ω hw ↦ by
      refine (Cluster.cuts (N := N) (u := u) (L := L) hw).trans_eq (congrArg card ?_)
      ext i
      simp only [mem_filter,Set.mem_inter_iff,A,C,Set.mem_ofPred_eq])
  refine hb.trans ?_
  unfold returnMass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have he : μ.real (A i ∩ C i) = μ.real (A i) * μ.real (C i) :=
    (congrArg ENNReal.toReal (h.cluster_indep (mem_range.mp hi).le L D).measure_inter_eq_mul).trans
      ENNReal.toReal_mul
  rw [he]
  exact mul_le_mul_of_nonneg_left (h.cluster_shift (mem_range.mp hi).le L D) measureReal_nonneg

theorem WordIID.cluster_tail (h : WordIID X μ N) (hu : 0 < u)
    (hr : 2 * returnMass N D X μ ≤ u) (k : ℕ) :
    μ.real {ω | Cluster N D (k*u) (X ω)} ≤ (1/2:ℝ)^k := by
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hu : (0:ℝ) < u)).mp
    have ht := h.cluster_step D (k*u) u
    refine ht.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hr
      (measureReal_nonneg (μ := μ) (s := {ω | Cluster N D (k*u) (X ω)}))
    linarith only [h₁,mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg u)]

theorem WordIID.occupation_tail (h : WordIID X μ N) (hu : 0 < u)
    (hr : 2 * returnMass N D X μ ≤ u) (k : ℕ) :
    μ.real {ω | ¬Occupation N (walk (X ω)) D (k*u)} ≤ N * (1/2:ℝ)^k := by
  let C (i : ℕ) := {ω | Cluster (N-i) D (k*u) (shiftWord i (X ω))}
  have hs : {ω | ¬Occupation N (walk (X ω)) D (k*u)} ⊆ ⋃ i ∈ range N, C i := by
    intro ω hw
    obtain ⟨i,hi,hh⟩ := cluster_of_not_occupation hw
    exact Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,hh⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ range N, (1/2:ℝ)^k := sum_le_sum (fun i hi ↦
      (h.cluster_shift (mem_range.mp hi).le (k*u) D).trans (h.cluster_tail hu hr k))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

#print axioms WordIID.cluster_tail
#print axioms WordIID.occupation_tail
end
end KiwiLean.P5d
