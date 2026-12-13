import KiwiLean.P5e.ConeCells

/-! Cone cell scores as marked words of independent Brownian pieces.
The segment-word probability law is unchanged; only the order tested
at the marked times is different. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Finset KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {N d : ℕ} {K : Set (VectorD d)}

private theorem path_accepts_closed (hk : IsClosed K) (s : Finset ℕ) :
    IsClosed {x | (pathLetter d).accepts (Step K) x s} := by
  let W := (ℕ → WalkPath d) × (ℕ → ↥unitInterval)
  let C := {p : W | Chain (Step K) ((pathLetter d).point p.1 p.2) s}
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
    exact hk.preimage ((hp _).sub (hp _))
  have he : {x | (pathLetter d).accepts (Step K) x s} = Prod.fst '' C := by
    ext x
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(x,t),ht,rfl⟩
    · rintro ⟨⟨y,t⟩,ht,rfl⟩
      exact ⟨t,ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

theorem piece_score (hk : IsClosed K) : WordScore ((pathLetter d).score (Step K)) :=
  (pathLetter d).wordScore _ (fun _ _ _ h ↦ by simpa only [Step,add_sub_add_left_eq_sub] using h)
    (fun s ↦ (path_accepts_closed hk s).measurableSet)

theorem compare_piece (hk : Pointed K) (hN : 0 < N) (u v w : VectorD d) :
    Step K (Real.sqrt N • (u-w)) (Real.sqrt N • (v-w)) ↔ Step K u v := by
  have hp : 0 < Real.sqrt N := by positivity
  unfold Step
  rw [← smul_sub,sub_sub_sub_cancel_right]
  constructor
  · intro h
    simpa only [inv_smul_smul₀ hp.ne'] using hk.smul _ (inv_pos.mpr hp).le _ h
  exact hk.smul _ hp.le _

theorem piece_accepts (hk : Pointed K) (hN : 0 < N) (f : WalkPath d) {s : Finset ℕ}
    (hs : s ⊆ range N) :
    (pathLetter d).accepts (Step K) (segmentWord hN f) s ↔ hits K N f s := by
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
      rw [segment_point hN f t (mem_range.mp (hs hi)),
        segment_point hN f t (mem_range.mp (hs hj)),compare_piece hk hN] at hh
      rw [he i hi,he j hj]
      exact hh
  · rintro ⟨u,hu,hf⟩
    have he (i : ℕ) (hi : i ∈ s) :=
      blockTime_onto hN ⟨i,mem_range.mp (hs hi)⟩ (hu i hi)
    choose! t ht using he
    refine ⟨t,?_⟩
    intro i hi j hj hij
    rw [segment_point hN f t (mem_range.mp (hs hi)),
      segment_point hN f t (mem_range.mp (hs hj)),compare_piece hk hN,ht i hi,ht j hj]
    exact hf i hi j hj hij

theorem pieces_eq (hk : Pointed K) (hN : 0 < N) (f : WalkPath d) :
    (pathLetter d).score (Step K) N (segmentWord hN f) = cells K N f := by
  apply le_antisymm
  · obtain ⟨s,hs,hh,he⟩ := (pathLetter d).attained (Step K) N (segmentWord hN f)
    exact he.ge.trans (le_optimum hs ((piece_accepts hk hN f hs).mp hh))
  · obtain ⟨s,hs,hh,he⟩ := cells_attained K N f
    exact he.ge.trans (le_optimum hs ((piece_accepts hk hN f hs).mpr hh))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem cell_geometric (hk : Pointed K) (hB : BrownianMesh X μ B) (hN : 0 < N) :
    Geometric (B : Measure (WalkPath d)) (cells K N) (tailWidth (cellAvg K N B)) := by
  have hh := ((piece_score hk.closed).restart (hB.wordIID hN)).geometric
  have he : wordPrefix ((pathLetter d).score (Step K)) (segmentWord hN) N = cells K N :=
    funext (pieces_eq hk hN)
  intro j
  specialize hh j
  unfold reaches at hh
  rw [he] at hh
  exact hh

theorem cell_second (hk : Pointed K) (hB : BrownianMesh X μ B) (hN : 0 < N) :
    moment K N B ≤ 54*(cellAvg K N B)^2 := by
  refine ((cell_geometric hk hB hN).second (tailWidth_pos _) (cells_le K N)
    (fun j ↦ (cells_closed hk.closed N j).measurableSet)).trans ?_
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (tailWidth_bound (mean_one hk.closed B hN)) 2
  linarith only [hsq]

#print axioms pieces_eq
#print axioms cell_geometric
#print axioms cell_second
end
end KiwiLean.P5e.KOrder