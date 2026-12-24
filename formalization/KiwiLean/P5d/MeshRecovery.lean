import KiwiLean.P5d.SegmentWord
import KiwiLean.P5d.MeshPrimitive

/-! Reconstruction and uniform approximation of any continuous path
starting at zero, using only normalized finite mesh increments. -/
namespace KiwiLean.P5d
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {m d N b : ℕ}

def recover (m : ℕ) (x : Fin (m+1) → VectorD d) :=
  polygonal (m+1) (extendWord x)

theorem recover_measurable (m : ℕ) : Measurable (recover (d := d) m) :=
  (polygonal_measurable _).comp (extendWord_measurable _)

theorem mesh_recover (m : ℕ) (x : Fin (m+1) → VectorD d) :
    meshSample m (recover m x) = meshPrimitive (m+1) x := by
  let X (_ : Unit) := extendWord x
  have he : blockSums (m+1) 1 X () = x := by
    funext j
    simp [blockSums,X,extendWord,j.isLt]
  have hw := primitive_walk m 1 X ()
  rw [he,mul_one] at hw
  exact hw.symm

theorem node_recover (m : ℕ) (x : Fin (m+1) → VectorD d) (i : Fin (m+2)) :
    meshSample m (recover m x) i = (Real.sqrt (m+1:ℕ))⁻¹ • walk (extendWord x) i.val := by
  have h := meshSample_walk m 1 (extendWord x) i
  rw [mul_one,one_mul] at h
  exact h

theorem point_cell (hN : 0 < N) (u : ↥unitInterval) : ∃ b < N, u ∈ cell N b := by
  let t := (N:ℝ)*(u:ℝ)
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) u.property.1
  have ht' : t ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) u.property.2
  by_cases h : ⌊t⌋₊ < N
  · exact ⟨_,h,Nat.floor_le ht,(Nat.lt_floor_add_one _).le⟩
  refine ⟨N-1,by omega,?_,?_⟩
  · exact (Nat.cast_le.mpr (by omega : N-1 ≤ ⌊t⌋₊)).trans (Nat.floor_le ht)
  · rw [Nat.cast_sub hN,Nat.cast_one,sub_add_cancel]
    exact ht'

theorem same_cell_dist (hN : 0 < N) {s t : ↥unitInterval}
    (hs : s ∈ cell N b) (ht : t ∈ cell N b) : dist s t ≤ 1/(N:ℝ) := by
  change dist (s:ℝ) (t:ℝ) ≤ _
  rw [Real.dist_eq,abs_le,← neg_div]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    linarith only [hs.1,ht.2]
  · apply (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    linarith only [hs.2,ht.1]

theorem meshNode_boundary (m : ℕ) (i : Fin (m+2)) :
    meshNode m i = boundary (m+1) i.val := by
  apply Subtype.ext
  simp [meshNode,boundary,min_eq_left (show i.val ≤ m+1 by omega)]

theorem recover_dist {f : WalkPath d} (hf : f 0 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : f ∉ badMesh m δ) :
    dist (recover m (fun b ↦ normalizedIncrement m b f)) f ≤ δ := by
  let x := fun b ↦ normalizedIncrement m b f
  have hx : meshSample m (recover m x) = meshSample m f :=
    (mesh_recover m x).trans (primitive_path m hf)
  apply (ContinuousMap.dist_le hδ).mpr
  intro u
  obtain ⟨j,hj,hu⟩ := point_cell (Nat.succ_pos m) u
  let b : Fin (m+1) := ⟨j,hj⟩
  have hp (i : Fin (m+2)) (hi : meshNode m i ∈ cell (m+1) j) :
      dist ((Real.sqrt (m+1:ℕ))⁻¹ • walk (extendWord x) i.val) (f u) ≤ δ := by
    rw [← node_recover m x i,hx]
    have hd := same_cell_dist (Nat.succ_pos m) hi hu
    rw [Nat.cast_succ] at hd
    exact le_of_not_gt (fun h ↦ hb ⟨_,_,hd,h⟩)
  have h₁ := hp b.castSucc (by
    rw [meshNode_boundary,Fin.val_castSucc,← blockTime_zero (Nat.succ_pos m) b]
    exact blockTime_cell (Nat.succ_pos m) b 0)
  have h₂ := hp b.succ (by
    rw [meshNode_boundary,Fin.val_succ,← blockTime_one (Nat.succ_pos m) b]
    exact blockTime_cell (Nat.succ_pos m) b 1)
  let r := ramp (m+1) j u
  have hlo : 0 ≤ r := le_min zero_le_one (le_max_left _ _)
  have hhi : r ≤ 1 := min_le_left _ _
  change dist (polygonal (m+1) (extendWord x) u) (f u) ≤ δ
  rw [polygonal_segment _ hj hu,smul_add,
    smul_comm (Real.sqrt (m+1:ℕ))⁻¹ (1-r),smul_comm (Real.sqrt (m+1:ℕ))⁻¹ r]
  exact Metric.mem_closedBall.mp ((convex_closedBall (f u) δ)
    (Metric.mem_closedBall.mpr h₁) (Metric.mem_closedBall.mpr h₂)
    (sub_nonneg.mpr hhi) hlo (sub_add_cancel _ _))

theorem recover_limit {f : WalkPath d} (hf : f 0 = 0) :
    Tendsto (fun m ↦ recover m (fun b ↦ normalizedIncrement m b f)) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∃ m, f ∉ badMesh m (ε/2) := by
    by_contra! h
    have hh := Set.mem_iInter.mpr h
    rw [badMesh_empty (half_pos hε)] at hh
    exact hh
  obtain ⟨m,hm⟩ := he
  filter_upwards [eventually_ge_atTop m] with i hi
  exact (recover_dist hf (half_pos hε).le (fun h ↦ hm (badMesh_anti _ hi h))).trans_lt
    (half_lt_self hε)

#print axioms recover_limit
end
end KiwiLean.P5d
