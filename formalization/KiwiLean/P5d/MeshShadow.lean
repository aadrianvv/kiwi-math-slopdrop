import KiwiLean.P5d.CellMoment

/-! A finite-dimensional alternative to invoking a functional CLT.
The mesh shadow of a closed set is taken only after imposing an
oscillation bound on the same path. An unrestricted projected closed
set need not be closed, so its closure is used in the finite mesh. -/
namespace KiwiLean.P5d
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d m : ℕ} {δ : ℝ}

def meshNode (m : ℕ) (i : Fin (m+2)) : ↥unitInterval :=
  ⟨(i.val:ℝ)/((m:ℝ)+1),unitInterval.div_mem (Nat.cast_nonneg i.val) (by positivity : 0 ≤ (m:ℝ)+1)
    (by exact_mod_cast (show i.val ≤ m+1 by omega))⟩

def meshSample (m : ℕ) (f : WalkPath d) (i : Fin (m+2)) := f (meshNode m i)

theorem meshSample_continuous (m : ℕ) : Continuous (meshSample (d := d) m) :=
  continuous_pi (fun i ↦ continuous_eval_const (meshNode m i))

theorem mesh_close (m : ℕ) (t : ↥unitInterval) :
    ∃ i : Fin (m+2), dist t (meshNode m i) ≤ 1/((m:ℝ)+1) := by
  let k := (m:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  let j := ⌊k*(t:ℝ)⌋₊
  have hj : (j:ℝ) ≤ k*(t:ℝ) := Nat.floor_le (mul_nonneg hk.le t.property.1)
  have hj' : k*(t:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (j:ℝ) ≤ (m:ℝ)+1 := hj.trans (mul_le_of_le_one_right hk.le t.property.2)
  have hbj : j ≤ m+1 := by exact_mod_cast hb
  refine ⟨⟨j,by omega⟩,?_⟩
  change dist (t:ℝ) ((j:ℝ)/k) ≤ 1/k
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by linarith)))]
  field_simp
  linarith

def badMesh (m : ℕ) (δ : ℝ) : Set (WalkPath d) :=
  {f | ∃ s t : ↥unitInterval, dist s t ≤ 1/((m:ℝ)+1) ∧ δ < dist (f s) (f t)}

theorem badMesh_open (m : ℕ) (δ : ℝ) : IsOpen (badMesh (d := d) m δ) := by
  have he : badMesh (d := d) m δ = ⋃ s : ↥unitInterval, ⋃ t : ↥unitInterval,
      ⋃ _ : dist s t ≤ 1/((m:ℝ)+1), {f : WalkPath d | δ < dist (f s) (f t)} := by
    ext f
    constructor
    · rintro ⟨s,t,hd,hgt⟩
      exact Set.mem_iUnion₂.mpr ⟨s,t,Set.mem_iUnion.mpr ⟨hd,hgt⟩⟩
    · intro h
      obtain ⟨s,t,h⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hd,hgt⟩ := Set.mem_iUnion.mp h
      exact ⟨s,t,hd,hgt⟩
  rw [he]
  refine isOpen_iUnion (fun s ↦ isOpen_iUnion (fun t ↦ isOpen_iUnion (fun _ ↦ ?_)))
  exact isOpen_lt continuous_const ((continuous_eval_const s).dist (continuous_eval_const t))

theorem badMesh_anti (δ : ℝ) : Antitone (fun m ↦ badMesh (d := d) m δ) := by
  intro i j hij f hf
  obtain ⟨s,t,hs,ht⟩ := hf
  exact ⟨s,t,hs.trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr hij) le_rfl)),ht⟩

theorem badMesh_empty (hδ : 0 < δ) : (⋂ m, badMesh (d := d) m δ) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη).exists
  obtain ⟨s,t,hst,hd⟩ := Set.mem_iInter.mp hf m
  exact hd.not_ge (h (hst.trans_lt hm)).le

/-- Oscillation tails vanish for any single probability law supported
on continuous paths. No Brownian modulus estimate is needed here. -/
theorem badMesh_vanishes (μ : ProbabilityMeasure (WalkPath d)) (hδ : 0 < δ) :
    Tendsto (fun m ↦ (μ : Measure (WalkPath d)).real (badMesh m δ)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := (μ : Measure (WalkPath d)))
    (fun m ↦ (badMesh_open m δ).measurableSet.nullMeasurableSet) (badMesh_anti δ)
    ⟨0,measure_ne_top _ _⟩
  rw [badMesh_empty hδ,measure_empty] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  exact hh

def shadow (m : ℕ) (δ : ℝ) (F : Set (WalkPath d)) :=
  closure (meshSample m '' (F \ badMesh m δ))

theorem shadow_upper (m : ℕ) (δ : ℝ) (F : Set (WalkPath d)) :
    F ⊆ meshSample m ⁻¹' shadow m δ F ∪ badMesh m δ := by
  intro f hf
  by_cases hb : f ∈ badMesh m δ
  · exact Or.inr hb
  · exact Or.inl (subset_closure ⟨f,⟨hf,hb⟩,rfl⟩)

/-- One common comparison path, selected from the mesh shadow, is
uniformly close. Choosing a different path for each coordinate or cell
would not give the needed conclusion. -/
theorem shadow_lower (m : ℕ) (hδ : 0 < δ) (F : Set (WalkPath d)) :
    meshSample m ⁻¹' shadow m δ F ⊆ Metric.cthickening (3*δ) F ∪ badMesh m δ := by
  intro f hf
  by_cases hb : f ∈ badMesh m δ
  · exact Or.inr hb
  left
  obtain ⟨_,⟨g,⟨hg,hg'⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp
    (show meshSample m f ∈ closure (meshSample m '' (F \ badMesh m δ)) from hf) δ hδ
  apply Metric.mem_cthickening_of_dist_le f g _ _ hg
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ 3*δ)).mpr
  intro t
  obtain ⟨i,hi⟩ := mesh_close m t
  have ha : dist (f t) (f (meshNode m i)) ≤ δ := le_of_not_gt (fun h ↦ hb ⟨_,_,hi,h⟩)
  have hc : dist (g t) (g (meshNode m i)) ≤ δ := le_of_not_gt (fun h ↦ hg' ⟨_,_,hi,h⟩)
  have hmid : dist (f (meshNode m i)) (g (meshNode m i)) ≤ δ :=
    (dist_le_pi_dist (meshSample m f) (meshSample m g) i).trans hd.le
  rw [dist_comm] at hc
  linarith only [ha,hc,hmid,dist_triangle (f t) (f (meshNode m i)) (g t),
    dist_triangle (f (meshNode m i)) (g (meshNode m i)) (g t)]

#print axioms mesh_close
#print axioms badMesh_vanishes
#print axioms shadow_lower
end
end KiwiLean.P5d
