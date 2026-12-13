import KiwiLean.P5d.SegmentLaw

/-! The integer-grid increments, without spatial normalization.
The grid walk is the vector of mesh samples translated by its initial value. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {N d i : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem WordIID.map {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {Y : Ω → ℕ → E} (h : WordIID Y μ N) {g : E → F} (hg : Measurable g) :
    WordIID (fun ω i ↦ g (Y ω i)) μ N where
  measurable := measurable_pi_iff.mpr (fun i ↦ hg.comp ((measurable_pi_apply i).comp h.measurable))
  independent := h.independent.comp (fun _ ↦ g) (fun _ ↦ hg)
  identical i j := (h.identical i j).comp hg

def starts (N : ℕ) (f : WalkPath d) (i : ℕ) := f (boundary N i)

def gridWord (hN : 0 < N) (f : WalkPath d) (i : ℕ) :=
  (Real.sqrt N)⁻¹ • segmentWord hN f i 1

theorem BrownianMesh.grid_iid (hB : BrownianMesh X μ B) (hN : 0 < N) :
    WordIID (gridWord (d := d) hN) (B : Measure (WalkPath d)) N := by
  let g (f : WalkPath d) := (Real.sqrt N)⁻¹ • f 1
  have he : Continuous (fun f : WalkPath d ↦ f 1) := continuous_eval_const _
  have hg : Measurable g := (he.const_smul (Real.sqrt N)⁻¹).measurable
  exact (hB.wordIID hN).map hg

theorem gridWord_apply (hN : 0 < N) (f : WalkPath d) (hi : i < N) :
    gridWord hN f i = starts N f (i+1) - starts N f i := by
  rw [gridWord,segmentWord_val hN f hi]
  change (Real.sqrt N)⁻¹ • (Real.sqrt N •
    (f (blockTime hN ⟨i,hi⟩ 1) - f (blockTime hN ⟨i,hi⟩ 0))) = _
  rw [inv_smul_smul₀ (by positivity : Real.sqrt N ≠ 0),blockTime_one,blockTime_zero]
  rfl

theorem grid_walk (hN : 0 < N) (f : WalkPath d) (hi : i ≤ N) :
    walk (gridWord hN f) i = starts N f i - f 0 := by
  calc
    _ = ∑ j ∈ range i, (starts N f (j+1) - starts N f j) :=
      sum_congr rfl fun j hj ↦ gridWord_apply hN f ((mem_range.mp hj).trans_le hi)
    _ = _ := by rw [sum_range_sub,starts,starts,boundary_zero]

theorem starts_eq_mesh (m : ℕ) (f : WalkPath d) (hi : i < m+1) :
    starts (m+1) f i = extendWord (meshSample m f) i := by
  rw [starts,extendWord,dite_eq_left (show i < m+2 by omega),meshSample]
  apply congrArg f
  apply Subtype.ext
  change ((min i (m+1):ℕ):ℝ)/((m+1:ℕ):ℝ) = (i:ℝ)/((m:ℝ)+1)
  rw [min_eq_left hi.le,Nat.cast_succ]

theorem starts_near {m : ℕ} {f : WalkPath d} {a : ℝ} (hb : f ∉ badMesh m a)
    (hi : i < m+1) {t : ↥unitInterval} (ht : t ∈ cell (m+1) i) :
    dist (starts (m+1) f i) (f t) ≤ a := by
  refine le_of_not_gt (fun hh ↦ hb ⟨boundary (m+1) i,t,?_,hh⟩)
  obtain ⟨hl,hu⟩ := ht
  change dist (((min i (m+1):ℕ):ℝ)/((m+1:ℕ):ℝ)) (t:ℝ) ≤ _
  rw [min_eq_left hi.le,← Nat.cast_succ,Real.dist_eq]
  let q := ((m+1:ℕ):ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hlo : (i:ℝ)/q ≤ (t:ℝ) := (div_le_iff₀ hq).mpr (by unfold q; linarith only [hl])
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  change -((i:ℝ)/q-(t:ℝ)) ≤ 1/q
  have hhi : q*(t:ℝ) ≤ i+1 := hu
  field_simp
  linarith only [hhi]

#print axioms BrownianMesh.grid_iid
#print axioms grid_walk
#print axioms starts_near
end
end KiwiLean.P5d
