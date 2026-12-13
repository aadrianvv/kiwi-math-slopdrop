import KiwiLean.P5d.MarkedScore
import KiwiLean.P5d.CellRefinement

/-! A word of path segments records increments from the segment's
own starting point. The cumulative displacement telescopes at every
selected time, including shared boundaries. -/
namespace KiwiLean.P5d
open Finset MeasureTheory
noncomputable section

variable {N d i : ℕ}

def pathLetter (d : ℕ) : Alphabet (WalkPath d) ↥unitInterval d :=
  ⟨fun f ↦ f 1,fun f t ↦ f t⟩

private theorem path_accepts_closed (s : Finset ℕ) :
    IsClosed {x | (pathLetter d).accepts (· ≤ ·) x s} := by
  let W := (ℕ → WalkPath d) × (ℕ → ↥unitInterval)
  let C := {p : W | Chain (· ≤ ·) ((pathLetter d).point p.1 p.2) s}
  have hp (i : ℕ) : Continuous (fun p : W ↦ (pathLetter d).point p.1 p.2 i) := by
    change Continuous (fun p : W ↦ (∑ j ∈ range i, p.1 j 1) + p.1 i (p.2 i))
    apply Continuous.add
    · exact continuous_finsetSum _ (fun j _ ↦
        (continuous_eval_const 1).comp ((continuous_apply j).comp continuous_fst))
    · exact ((continuous_apply i).comp continuous_fst).eval
        ((continuous_apply i).comp continuous_snd)
  have hc : IsClosed C := by
    unfold C
    simp only [Chain,Set.ofPred_forall]
    iterate 5 (apply isClosed_iInter; intro)
    exact isClosed_le (hp _) (hp _)
  have he : {x | (pathLetter d).accepts (· ≤ ·) x s} = Prod.fst '' C := by
    ext x
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(x,t),ht,rfl⟩
    · rintro ⟨⟨y,t⟩,ht,rfl⟩
      exact ⟨t,ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

theorem path_wordScore (d : ℕ) : WordScore ((pathLetter d).score (· ≤ ·)) :=
  (pathLetter d).wordScore _ (fun _ _ _ h ↦ le_of_add_le_add_left h)
    (fun s ↦ (path_accepts_closed s).measurableSet)

def segment (hN : 0 < N) (b : Fin N) (f : WalkPath d) : WalkPath d where
  toFun t := Real.sqrt N • (zoom hN f b t - zoom hN f b 0)
  continuous_toFun := by
    have hc : Continuous (fun _t : ↥unitInterval ↦ zoom hN f b 0) := continuous_const
    exact ((zoom hN f b).continuous.sub hc).const_smul (Real.sqrt N)

theorem segment_measurable (hN : 0 < N) (b : Fin N) :
    Measurable (segment (d := d) hN b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he (r : ↥unitInterval) : Continuous (fun f : WalkPath d ↦ f (blockTime hN b r)) :=
    continuous_eval_const _
  exact (((he t).sub (he 0)).const_smul (Real.sqrt N)).measurable

def segmentWord (hN : 0 < N) (f : WalkPath d) :=
  extendWord (fun b ↦ segment hN b f)

theorem segmentWord_val (hN : 0 < N) (f : WalkPath d) (hi : i < N) :
    segmentWord hN f i = segment hN ⟨i,hi⟩ f := by
  simp only [segmentWord,extendWord,dite_eq_left hi]

def boundary (N i : ℕ) : ↥unitInterval :=
  ⟨((min i N:ℕ):ℝ)/N,unitInterval.div_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (min_le_right _ _))⟩

@[simp] theorem boundary_zero (N : ℕ) : boundary N 0 = 0 := by
  apply Subtype.ext
  simp [boundary]

theorem blockTime_zero (hN : 0 < N) (b : Fin N) :
    blockTime hN b 0 = boundary N b.val := by
  apply Subtype.ext
  simp [blockTime,boundary]

theorem blockTime_one (hN : 0 < N) (b : Fin N) :
    blockTime hN b 1 = boundary N (b.val+1) := by
  apply Subtype.ext
  simp [blockTime,boundary]

theorem blockTime_cell (hN : 0 < N) (b : Fin N) (t : ↥unitInterval) :
    blockTime hN b t ∈ cell N b.val := by
  have he : (N:ℝ)*(blockTime hN b t:ℝ) = (b.val:ℝ)+(t:ℝ) :=
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)
  exact ⟨(le_add_of_nonneg_right t.property.1).trans he.ge,
    he.le.trans (add_le_add le_rfl t.property.2)⟩

theorem blockTime_onto (hN : 0 < N) (b : Fin N) {u : ↥unitInterval}
    (hu : u ∈ cell N b.val) : ∃ t, blockTime hN b t = u := by
  obtain ⟨t,_,ht⟩ := cell_zoom hN one_pos b (Nat.zero_lt_one)
    (show u ∈ cell (N*1) (1*b.val+0) by simpa using hu)
  exact ⟨t,ht⟩

theorem segment_point (hN : 0 < N) (f : WalkPath d) (t : ℕ → ↥unitInterval)
    (hi : i < N) :
    (pathLetter d).point (segmentWord hN f) t i =
      Real.sqrt N • (f (blockTime hN ⟨i,hi⟩ (t i)) - f 0) := by
  let g (j : ℕ) := f (boundary N j)
  have he : walk ((pathLetter d).exit ∘ segmentWord hN f) i =
      ∑ j ∈ range i, Real.sqrt N • (g (j+1) - g j) := by
    unfold walk
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := (mem_range.mp hj).trans hi
    rw [Function.comp_apply,segmentWord_val hN f hj']
    change Real.sqrt N • (f (blockTime hN ⟨j,hj'⟩ 1) - f (blockTime hN ⟨j,hj'⟩ 0)) = _
    rw [blockTime_one,blockTime_zero]
  rw [← smul_sum,sum_range_sub] at he
  rw [Alphabet.point,he,segmentWord_val hN f hi]
  change Real.sqrt N • (g i - g 0) +
    Real.sqrt N • (f (blockTime hN ⟨i,hi⟩ (t i)) - f (blockTime hN ⟨i,hi⟩ 0)) = _
  unfold g
  rw [boundary_zero,blockTime_zero,← smul_add]
  congr 1
  abel

theorem segment_order (hN : 0 < N) (u v w : VectorD d) :
    Real.sqrt N • (u-w) ≤ Real.sqrt N • (v-w) ↔ u ≤ v := by
  have hp : 0 < Real.sqrt N := by positivity
  constructor
  · intro h c
    have hc : Real.sqrt N * (u c-w c) ≤ Real.sqrt N * (v c-w c) := h c
    exact (sub_le_sub_iff_right _).mp ((mul_le_mul_iff_right₀ hp).mp hc)
  · intro h c
    exact mul_le_mul_of_nonneg_left (sub_le_sub (h c) (le_refl (w c))) hp.le

theorem segment_accepts (hN : 0 < N) (f : WalkPath d) {s : Finset ℕ}
    (hs : s ⊆ range N) :
    (pathLetter d).accepts (· ≤ ·) (segmentWord hN f) s ↔ Hits N f s := by
  constructor
  · rintro ⟨t,ht⟩
    let u (i : ℕ) := if hi : i < N then blockTime hN ⟨i,hi⟩ (t i) else 0
    have he (i : ℕ) (hi : i ∈ s) :
        u i = blockTime hN ⟨i,mem_range.mp (hs hi)⟩ (t i) :=
      dite_eq_left (mem_range.mp (hs hi))
    refine ⟨u,?_,?_⟩
    · intro i hi
      rw [he i hi]
      exact blockTime_cell hN ⟨i,mem_range.mp (hs hi)⟩ (t i)
    · intro i hi j hj hij
      have hh := ht i hi j hj hij
      change (pathLetter d).point (segmentWord hN f) t i ≤
        (pathLetter d).point (segmentWord hN f) t j at hh
      rw [segment_point hN f t (mem_range.mp (hs hi)),
        segment_point hN f t (mem_range.mp (hs hj)),segment_order hN] at hh
      rw [he i hi,he j hj]
      exact hh
  · rintro ⟨u,hu,hf⟩
    have he (i : ℕ) (hi : i ∈ s) :=
      blockTime_onto hN ⟨i,mem_range.mp (hs hi)⟩ (hu i hi)
    choose! t ht using he
    refine ⟨t,?_⟩
    intro i hi j hj hij
    rw [segment_point hN f t (mem_range.mp (hs hi)),
      segment_point hN f t (mem_range.mp (hs hj)),segment_order hN,ht i hi,ht j hj]
    exact hf i hi j hj hij

theorem segment_score (hN : 0 < N) (f : WalkPath d) :
    (pathLetter d).score (· ≤ ·) N (segmentWord hN f) = count N f := by
  apply le_antisymm
  · obtain ⟨s,hs,hh,he⟩ := (pathLetter d).attained (· ≤ ·) N (segmentWord hN f)
    exact he.ge.trans (le_optimum hs ((segment_accepts hN f hs).mp hh))
  · obtain ⟨s,hs,hh,he⟩ := count_attained N f
    exact he.ge.trans (le_optimum hs ((segment_accepts hN f hs).mpr hh))

#print axioms path_wordScore
#print axioms segment_score
end
end KiwiLean.P5d
