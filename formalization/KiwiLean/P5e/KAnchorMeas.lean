import KiwiLean.P5e.KAnchor

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

private abbrev Params (d : ℕ) := Path d × ℝ≥0 × ℝ≥0
private abbrev Window (m : ℕ) := ℕ → Icc (0:ℝ≥0) (m:ℝ≥0)

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

variable (Q : Direction d)

private def boundedLadder (n m : ℕ) (p : Params d × Window m) : Prop :=
  (p.2 0 : ℝ≥0) = p.1.2.1 ∧ (p.2 n : ℝ≥0) = p.1.2.2 ∧
  Ladder Q p.1.1 n (fun i ↦ p.2 i)

private theorem bounded_closed (n m : ℕ) :
    IsClosed {p : Params d × Window m | boundedLadder Q n m p} := by
  let X := Params d × Window m
  have ht (i : ℕ) : Continuous (fun p : X ↦ (p.2 i:ℝ≥0)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have he (i : ℕ) : Continuous (fun p : X ↦ p.1.1 (p.2 i)) :=
    continuous_fst.fst.eval (ht i)
  refine (isClosed_eq (ht 0) continuous_fst.snd.fst).inter ?_
  refine (isClosed_eq (ht n) continuous_fst.snd.snd).inter ?_
  change IsClosed ({p : X | ∀ i < n, (p.2 i:ℝ≥0) ≤ p.2 (i+1)} ∩
    {p : X | ∀ i < n, toEuclidean d (p.1.1 (p.2 (i+1))-p.1.1 (p.2 i))-Q.v ∈ Q.K})
  exact (closed_all fun i ↦ closed_all fun _ ↦ isClosed_le (ht i) (ht (i+1))).inter
    (closed_all fun i ↦ closed_all fun _ ↦ Q.cone.closed.preimage
      (((toEuclidean d).continuous.comp ((he (i+1)).sub (he i))).sub continuous_const))

private theorem projected (n : ℕ) :
    {p : Params d | Anchored Q p.1 p.2.1 p.2.2 n} =
      ⋃ m : ℕ, Prod.fst '' {z : Params d × Window m | boundedLadder Q n m z} := by
  ext p
  constructor
  · rintro ⟨u,hu,hv,hl⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (u n)
    let w : Window m := fun i ↦ ⟨u (min i n),zero_le,
      (hl.mono (min_le_right i n) le_rfl).trans hm.le⟩
    have he (i : ℕ) (hi : i ≤ n) : (w i:ℝ≥0) = u i := by simp [w,min_eq_left hi]
    refine mem_iUnion.mpr ⟨m,(p,w),?_,rfl⟩
    change (w 0 : ℝ≥0) = p.2.1 ∧ (w n : ℝ≥0) = p.2.2 ∧
      Ladder Q p.1 n (fun i ↦ (w i:ℝ≥0))
    refine ⟨(he 0 (Nat.zero_le _)).trans hu,(he n le_rfl).trans hv,?_,?_⟩
    · intro i hi
      simpa only [he i hi.le, he (i+1) hi] using hl.1 i hi
    · intro i hi
      simpa only [he i hi.le, he (i+1) hi] using hl.2 i hi
  intro hp
  obtain ⟨m,hm⟩ := mem_iUnion.mp hp
  obtain ⟨⟨q,w⟩,hw,rfl⟩ := hm
  exact ⟨fun i ↦ (w i:ℝ≥0),hw⟩

theorem anchored_measurable (n : ℕ) :
    MeasurableSet {p : Path d × ℝ≥0 × ℝ≥0 | Anchored Q p.1 p.2.1 p.2.2 n} := by
  rw [projected Q]
  exact MeasurableSet.iUnion fun m ↦
    (isClosedMap_fst_of_compactSpace _ (bounded_closed Q n m)).measurableSet

theorem score_measurable : Measurable (fun p : Path d × ℝ≥0 × ℝ≥0 ↦ score Q p.1 p.2.1 p.2.2) := by
  apply measurable_of_Ici
  intro i
  change MeasurableSet {p : Params d | i ≤ score Q p.1 p.2.1 p.2.2}
  by_cases hi : i = 0
  · simp [hi]
  have he : {p : Params d | i ≤ score Q p.1 p.2.1 p.2.2} =
      ⋃ (n : ℕ) (_ : i ≤ n), {p : Params d | Anchored Q p.1 p.2.1 p.2.2 n} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    constructor
    · intro h
      rcases score_spec Q p.1 p.2.1 p.2.2 with hz|ha
      · omega
      exact ⟨_,h,ha⟩
    rintro ⟨n,hn,ha⟩
    exact hn.trans ha.le_score
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ anchored_measurable Q n

theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Path d} {s t : Ω → ℝ≥0}
    (hx : Measurable x) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun ω ↦ score Q (x ω) (s ω) (t ω)) :=
  (score_measurable Q).comp (hx.prodMk (hs.prodMk ht))

#print axioms measurable_score

end
end KiwiLean.P5e.KBonus
