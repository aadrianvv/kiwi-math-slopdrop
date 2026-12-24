import KiwiLean.P5d.EndpointGaussian
import KiwiLean.P5d.MeshConvergence

/-! Compactness from the oscillation criterion used for polygonal walks.
No Brownian law is needed here. -/
namespace KiwiLean.P5d
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

private def modulusSet (u : ℕ → ℕ) : Set (↥unitInterval → VectorD d) :=
  {g | g 0 = 0 ∧ ∀ n : ℕ, ∀ s t : ↥unitInterval, dist s t ≤ 1/((u n:ℝ)+1) →
    dist (g s) (g t) ≤ 1/((n:ℝ)+1)}

private theorem closed_forall {E : Type} [TopologicalSpace E] {I : Sort*}
    {P : E → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

private theorem modulus_closed (u : ℕ → ℕ) : IsClosed (modulusSet (d := d) u) := by
  unfold modulusSet
  apply IsClosed.inter
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact closed_forall (fun _ ↦ closed_forall (fun s ↦ closed_forall (fun t ↦
      closed_forall (fun _ ↦ isClosed_le ((continuous_apply s).dist (continuous_apply t))
        continuous_const))))

private theorem modulus_continuous {u : ℕ → ℕ} {g : ↥unitInterval → VectorD d}
    (hg : g ∈ modulusSet u) : Continuous g := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  exact ⟨1/((u n:ℝ)+1),by positivity,fun s hs ↦ (hg.2 n s t hs.le).trans_lt hn⟩

private theorem modulus_bounded {u : ℕ → ℕ} {g : ↥unitInterval → VectorD d}
    (hg : g ∈ modulusSet u) (t : ↥unitInterval) : dist (g t) 0 ≤ (u 0:ℝ)+2 := by
  let m := u 0
  have hd (s t : ↥unitInterval) (h : dist s t ≤ 1/((m:ℝ)+1)) : dist (g s) (g t) ≤ 1 := by
    simpa using hg.2 0 s t h
  have hi (i : Fin (m+2)) : dist (g (meshNode m i)) 0 ≤ i.val := by
    induction i using Fin.induction with
    | zero =>
      have h₀ : meshNode m 0 = 0 := by ext; simp [meshNode]
      rw [h₀,hg.1,dist_self]
      exact Nat.cast_nonneg _
    | succ i ih =>
      have he : dist (meshNode m i.succ) (meshNode m i.castSucc) ≤ 1/((m:ℝ)+1) := by
        change dist (((i.val+1:ℕ):ℝ)/((m:ℝ)+1)) ((i.val:ℝ)/((m:ℝ)+1)) ≤ _
        rw [Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
          abs_of_nonneg (by positivity)]
      refine (dist_triangle _ (g (meshNode m i.castSucc)) _).trans ?_
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_comm (i.val:ℝ)]
      exact add_le_add (hd _ _ he) ih
  obtain ⟨i,hi'⟩ := mesh_close m t
  have hb : (i.val:ℝ) ≤ (u 0:ℝ)+1 := by
    exact_mod_cast (show i.val ≤ u 0+1 from Nat.le_of_lt_succ i.isLt)
  exact (dist_triangle _ (g (meshNode m i)) _).trans
    ((add_le_add (hd _ _ hi') ((hi i).trans hb)).trans (by linarith))

private def coreSet (u : ℕ → ℕ) : Set (WalkPath d) := {g | g.toFun ∈ modulusSet u}

private theorem compact_coreSet (u : ℕ → ℕ) : IsCompact (coreSet (d := d) u) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' coreSet (d := d) u = modulusSet u := by
      ext g
      exact ⟨fun ⟨_,hf,hfg⟩ ↦ hfg ▸ hf,fun hg ↦ ⟨⟨g,modulus_continuous hg⟩,hg,rfl⟩⟩
    rw [he]
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (s := fun _ : ↥unitInterval ↦
        Metric.closedBall (0 : VectorD d) ((u 0:ℝ)+2)) (fun _ ↦ isCompact_closedBall _ _))
      (modulus_closed u) ?_
    exact fun _ hg t _ ↦ Metric.mem_closedBall.mpr (modulus_bounded hg t)
  · intro s
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
    refine ⟨1/((u n:ℝ)+1),by positivity,fun t ht f ↦ ?_⟩
    have hf : f.val.toFun ∈ modulusSet u := f.property
    exact (hf.2 n s t ((dist_comm _ _).trans_le ht.le)).trans_lt hn

variable {ν : ℕ → ProbabilityMeasure (WalkPath d)}

private theorem uniform_bad (ht : MeshTight ν) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} (hr : 0 < r) :
    ∃ m, ∀ n, (ν n : Measure (WalkPath d)) (badMesh m δ) ≤ (r:ℝ≥0∞) := by
  obtain ⟨k,hk⟩ := ht δ hδ (r:ℝ) hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  have hh : ∀ᶠ m in atTop, ∀ n ∈ Set.Iio N, (ν n : Measure (WalkPath d)).real
      (badMesh m δ) ≤ r :=
    (eventually_all_finite (Set.finite_Iio N)).mpr fun n _ ↦
      (badMesh_vanishes (ν n) hδ).eventually_le_const hr
  obtain ⟨m,hm,hk'⟩ := (hh.and (eventually_ge_atTop k)).exists
  refine ⟨m,fun n ↦ measure_le_nnreal_of_real_le ?_⟩
  rcases lt_or_ge n N with h|h
  · exact hm n h
  exact (measureReal_mono (badMesh_anti δ hk')).trans (hN n h)

theorem MeshTight.subsequence (ht : MeshTight ν)
    (hz : ∀ n, ∀ᵐ f ∂(ν n : Measure (WalkPath d)), f 0 = 0) :
    ∃ B : ProbabilityMeasure (WalkPath d), ∃ f : ℕ → ℕ,
      StrictMono f ∧ Tendsto (ν ∘ f) atTop (𝓝 B) := by
  refine limit_of_compact_tails ν (fun ε hε ↦ ?_)
  obtain ⟨r,hr,hr'⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose u hu using fun k : ℕ ↦ uniform_bad ht (by positivity : 0 < 1/((k:ℝ)+1)) (hr k)
  refine ⟨coreSet u,compact_coreSet u,fun n ↦ ?_⟩
  let μ := (ν n : Measure (WalkPath d))
  let E (k : ℕ) := badMesh (d := d) (u k) (1/((k:ℝ)+1))
  have hs : (coreSet u)ᶜ ⊆ {g : WalkPath d | ¬g 0 = 0} ∪ ⋃ k, E k := by
    intro g hg
    by_cases h : g 0 = 0
    · right
      by_contra hb
      exact hg ⟨h,fun k s t ht' ↦ le_of_not_gt (fun hl ↦
        hb (Set.mem_iUnion.mpr ⟨k,s,t,ht',hl⟩))⟩
    exact Or.inl h
  have hzero : μ {g : WalkPath d | ¬g 0 = 0} = 0 := ae_iff.mp (hz n)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [show (ν n : Measure (WalkPath d)) {g | ¬g 0 = 0} = 0 from hzero,zero_add]
  exact (measure_iUnion_le E).trans ((ENNReal.tsum_le_tsum (fun k ↦ hu k n)).trans hr'.le)

#print axioms MeshTight.subsequence
end
end KiwiLean.P5d
