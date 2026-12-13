import KiwiLean.P5e.AnchorBasic

/-! Compact projections prove measurability for random endpoints.
There is never a measurable-choice hypothesis on optimal chains. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart Set
open scoped NNReal
noncomputable section

private abbrev Params := Path × ℝ≥0 × ℝ≥0
private abbrev Window (m : ℕ) := ℕ → Icc (0:ℝ≥0) (m:ℝ≥0)

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

private def boundedLadder (n m : ℕ) (p : Params × Window m) : Prop :=
  (p.2 0 : ℝ≥0) = p.1.2.1 ∧ (p.2 n : ℝ≥0) = p.1.2.2 ∧
  Ladder p.1.1 n (fun i ↦ p.2 i)

private theorem bounded_closed (n m : ℕ) :
    IsClosed {p : Params × Window m | boundedLadder n m p} := by
  let X := Params × Window m
  have ht (i : ℕ) : Continuous (fun p : X ↦ (p.2 i:ℝ≥0)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have he (i : ℕ) (r : Fin 2) : Continuous (fun p : X ↦ p.1.1 (p.2 i) r) :=
    (continuous_apply r).comp (continuous_fst.fst.eval (ht i))
  refine (isClosed_eq (ht 0) continuous_fst.snd.fst).inter ?_
  refine (isClosed_eq (ht n) continuous_fst.snd.snd).inter ?_
  change IsClosed ({p : X | ∀ i < n, (p.2 i:ℝ≥0) ≤ p.2 (i+1)} ∩
    {p : X | ∀ i < n, ∀ c, p.1.1 (p.2 i) c + 1 ≤ p.1.1 (p.2 (i+1)) c})
  exact (closed_all fun i ↦ closed_all fun _ ↦ isClosed_le (ht i) (ht (i+1))).inter
    (closed_all fun i ↦ closed_all fun _ ↦ closed_all fun c ↦
      isClosed_le ((he i c).add continuous_const) (he (i+1) c))

private theorem projected (n : ℕ) :
    {p : Params | Anchored p.1 p.2.1 p.2.2 n} =
      ⋃ m : ℕ, Prod.fst '' {z : Params × Window m | boundedLadder n m z} := by
  ext p
  constructor
  · rintro ⟨u,hu,hv,hl⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (u n)
    let w : Window m := fun i ↦ ⟨u (min i n),zero_le,
      (hl.mono (min_le_right i n) le_rfl).trans hm.le⟩
    have he (i : ℕ) (hi : i ≤ n) : (w i:ℝ≥0) = u i := by simp [w,min_eq_left hi]
    refine mem_iUnion.mpr ⟨m,(p,w),?_,rfl⟩
    change (w 0 : ℝ≥0) = p.2.1 ∧ (w n : ℝ≥0) = p.2.2 ∧
      Ladder p.1 n (fun i ↦ (w i:ℝ≥0))
    refine ⟨(he 0 (Nat.zero_le _)).trans hu,(he n le_rfl).trans hv,?_,?_⟩
    · intro i hi
      simpa only [he i hi.le, he (i+1) hi] using hl.1 i hi
    · intro i hi c
      simpa only [he i hi.le, he (i+1) hi] using hl.2 i hi c
  intro hp
  obtain ⟨m,hm⟩ := mem_iUnion.mp hp
  obtain ⟨⟨q,w⟩,hw,rfl⟩ := hm
  exact ⟨fun i ↦ (w i:ℝ≥0),hw⟩

theorem anchored_measurable (n : ℕ) :
    MeasurableSet {p : Path × ℝ≥0 × ℝ≥0 | Anchored p.1 p.2.1 p.2.2 n} := by
  rw [projected]
  exact MeasurableSet.iUnion fun m ↦
    (isClosedMap_fst_of_compactSpace _ (bounded_closed n m)).measurableSet

theorem score_measurable : Measurable (fun p : Path × ℝ≥0 × ℝ≥0 ↦ score p.1 p.2.1 p.2.2) := by
  apply measurable_of_Ici
  intro i
  change MeasurableSet {p : Params | i ≤ score p.1 p.2.1 p.2.2}
  by_cases hi : i = 0
  · simp [hi]
  have he : {p : Params | i ≤ score p.1 p.2.1 p.2.2} =
      ⋃ (n : ℕ) (_ : i ≤ n), {p : Params | Anchored p.1 p.2.1 p.2.2 n} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    constructor
    · intro h
      rcases score_spec p.1 p.2.1 p.2.2 with hz|ha
      · omega
      exact ⟨_,h,ha⟩
    rintro ⟨n,hn,ha⟩
    exact hn.trans ha.le_score
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ anchored_measurable n

theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Path} {s t : Ω → ℝ≥0}
    (hx : Measurable x) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun ω ↦ score (x ω) (s ω) (t ω)) :=
  score_measurable.comp (hx.prodMk (hs.prodMk ht))

#print axioms measurable_score
end
end KiwiLean.P5e.Bonus