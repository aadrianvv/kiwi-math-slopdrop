import KiwiLean.P5d.Cluster

/-! All cluster tests are finite-prefix events. For a finite iid word,
a cut before letter i makes the origin test at i independent of the
cluster test on the suffix starting at i. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {N d L u i : ℕ} {D : ℝ} {x : ℕ → VectorD d} {s : Finset ℕ}

theorem Cluster.mono {M : ℕ} (h : Cluster N D L x) (hN : N ≤ M) :
    Cluster M D L x := by
  obtain ⟨s,hs,hh⟩ := h
  exact ⟨s,hs.trans (range_mono hN),hh⟩

private theorem extended_walk (N : ℕ) (x : ℕ → VectorD d) (hi : i < N) :
    walk (extendWord (fun i : Fin N ↦ x i.val)) i = walk x i := by
  unfold walk
  refine sum_congr rfl fun j hj ↦ ?_
  rw [extendWord,dite_eq_left ((mem_range.mp hj).trans hi)]

theorem extended_cluster (N L : ℕ) (D : ℝ) (x : ℕ → VectorD d) :
    Cluster N D L (extendWord (fun i : Fin N ↦ x i.val)) ↔ Cluster N D L x := by
  unfold Cluster SmallDiameter
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
  refine and_congr_right (fun _ ↦ and_congr ?_ ?_)
  · refine forall_congr' fun i ↦ forall_congr' fun hi ↦
      forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
    rw [extended_walk N x (mem_range.mp (hs hi)),extended_walk N x (mem_range.mp (hs hj))]
  · refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    rw [extended_walk N x (mem_range.mp (hs hi))]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ → VectorD d}

theorem cluster_measurable (X : Ω → ℕ → VectorD d) (D : ℝ) (L : ℕ)
    (hX : ∀ i < N, Measurable (fun ω ↦ X ω i)) :
    MeasurableSet {ω | Cluster N D L (X ω)} := by
  let T := (range N).powerset.filter (fun s ↦ L ≤ s.card)
  have he : {ω | Cluster N D L (X ω)} = ⋃ s ∈ T,
      {ω | SmallDiameter (walk (X ω)) D s ∧ ∀ j ∈ s, dist (walk (X ω) j) 0 ≤ D} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Cluster,Set.mem_iUnion,exists_prop,T,mem_filter,mem_powerset,
      and_assoc]
  rw [he]
  refine T.measurableSet_biUnion (fun s hs ↦ ?_)
  have hm (j : ℕ) (hj : j ∈ s) : Measurable (fun ω ↦ walk (X ω) j) := by
    have hh := mem_range.mp ((mem_powerset.mp (mem_filter.mp hs).1) hj)
    exact Finset.measurable_fun_sum _ (fun i hi ↦ hX i ((mem_range.mp hi).trans hh))
  simp only [SmallDiameter,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    exact measurableSet_le ((hm i hi).dist (hm j hj)) measurable_const
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    exact measurableSet_le ((hm i hi).dist measurable_const) measurable_const

theorem WordIID.cluster_shift [IsProbabilityMeasure μ] (h : WordIID X μ N) (hi : i ≤ N) (L : ℕ) (D : ℝ) :
    μ.real {ω | Cluster (N-i) D L (shiftWord i (X ω))} ≤ μ.real {ω | Cluster N D L (X ω)} := by
  let k := N-i
  have hh := ((h.same_window (k := i) (m := k) (Nat.add_sub_of_le hi).le).comp
    (extendWord_measurable k)).measure_mem_eq
      (cluster_measurable (N := k) id D L (fun j _ ↦ measurable_pi_apply j))
  change μ {ω | Cluster k D L (extendWord (fun j : Fin k ↦ X ω (i+j.val)))} =
    μ {ω | Cluster k D L (extendWord (fun j : Fin k ↦ X ω j.val))} at hh
  have h₁ (ω : Ω) : Cluster k D L (extendWord (fun j : Fin k ↦ X ω (i+j.val))) ↔
      Cluster k D L (shiftWord i (X ω)) := extended_cluster k L D (shiftWord i (X ω))
  simp_rw [h₁,extended_cluster] at hh
  exact (congrArg ENNReal.toReal hh).le.trans
    (measureReal_mono (fun _ hw ↦ Cluster.mono hw (Nat.sub_le _ _)) (measure_ne_top μ _))

theorem WordIID.cluster_indep (h : WordIID X μ N) (hi : i ≤ N) (L : ℕ) (D : ℝ) :
    IndepSet {ω | dist (walk (X ω) i) 0 ≤ D}
      {ω | Cluster (N-i) D L (shiftWord i (X ω))} μ := by
  let M (j : Fin N) := MeasurableSpace.comap (fun ω ↦ X ω j.val) inferInstance
  have hm (j : Fin N) : M j ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply j.val).comp h.measurable).comap_le
  have hd : Disjoint {j : Fin N | j.val < i} {j : Fin N | i ≤ j.val} :=
    Set.disjoint_left.mpr (fun j hj hk ↦ not_lt_of_ge (show i ≤ j.val from hk) hj)
  apply (indep_iSup_of_disjoint hm h.independent.iIndep hd).indepSet_of_measurableSet
  · let _ : MeasurableSpace Ω := ⨆ j ∈ {r : Fin N | r.val < i}, M j
    have hw : Measurable (fun ω ↦ walk (X ω) i) := by
      unfold walk
      apply Finset.measurable_fun_sum
      intro l hl
      let j : Fin N := ⟨l,(mem_range.mp hl).trans_le hi⟩
      exact Measurable.of_comap_le
        (le_iSup₂_of_le j (show j ∈ {r : Fin N | r.val < i} from mem_range.mp hl) le_rfl)
    exact measurableSet_le (hw.dist measurable_const) measurable_const
  · let _ : MeasurableSpace Ω := ⨆ j ∈ {r : Fin N | i ≤ r.val}, M j
    apply cluster_measurable (fun ω ↦ shiftWord i (X ω))
    intro l hl
    let j : Fin N := ⟨i+l,by omega⟩
    exact Measurable.of_comap_le
      (le_iSup₂_of_le j (show j ∈ {r : Fin N | i ≤ r.val} from Nat.le_add_right i l) le_rfl)

#print axioms WordIID.cluster_indep
#print axioms WordIID.cluster_shift
end
end KiwiLean.P5d
