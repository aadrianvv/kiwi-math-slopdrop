module

public import KiwiLean.P5a.AllocationScoreDefs
public import KiwiLean.P5a.AllocatedFresh

/-!
# Integrating the scores of the allocated rows

Partition by the two integer counts of the current row. On each event the
selected block of trees keeps its full joint law. Failed splits contribute
zero to both the realized and the expected child scores.
-/

@[expose] public section


namespace KiwiLean.P5a.Query.Window

open Forest Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a k m h i : ℕ}
    {δ u B : ℝ} (w : Window k m h δ) {X : Grid → Ω → Tree}

omit [MeasurableSpace Ω] in
private theorem allocation_sum (hu : u ≤ m) (hi : i < k) (Z : Ω → Grid → ℕ)
    (F : ℕ → ℕ → Ω → ℝ) (h₀ : ∀ b ω, F b 0 ω = 0) :
    (fun ω => F (w.reserve u (Z ω) i) (w.child u (Z ω) i) ω) =
      fun ω => ∑ p ∈ range (2*m+1) ×ˢ range (2*m+1),
        {x | Z x ∈ w.allocationEvent u i p.1 p.2}.indicator (F p.1 p.2) ω := by
  funext ω
  by_cases hg : w.good u (Z ω)
  · let b := w.reserve u (Z ω) i
    let c := w.child u (Z ω) i
    have hcnt := w.count_le hg hu hi
    have hb := (w.reserve_le hg hu hi).trans hcnt
    have hc : c ≤ 2*m := by
      unfold c
      rw [child, ite_eq_left hg]
      exact (Nat.sub_le _ _).trans hcnt
    rw [sum_eq_single_of_mem (b,c) (mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hb), mem_range.mpr (Nat.lt_succ_of_le hc)⟩)]
    · rw [Set.indicator_of_mem (show ω ∈ {x | Z x ∈ w.allocationEvent u i b c} from ⟨hg,rfl,rfl⟩)]
    · intro p _ hne
      refine Set.indicator_of_notMem (fun hp => hne ?_) _
      obtain ⟨_,h₁,h₂⟩ := (show Z ω ∈ w.allocationEvent u i p.1 p.2 from hp)
      exact Prod.ext h₁.symm h₂.symm
  · rw [child, ite_eq_right hg, h₀]
    exact (sum_eq_zero fun p _ => Set.indicator_of_notMem
      (fun hp => hg (show Z ω ∈ w.allocationEvent u i p.1 p.2 from hp).1) _).symm

/-- Averaging the realized score on a row is equivalent to averaging the
fixed-size expectations evaluated at the randomly allocated size. -/
theorem allocated_score_eq (hB : 0 ≤ B) (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k)
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p, HasLaw (X p) (treeLaw a).toMeasure μ)
    (hrow : ∀ b c, HasLaw (fun ω => Forest.row (array X ω) i b c)
      (forestLaw (treeLaw a) c).toMeasure μ)
    (hint : ∀ c, Integrable (capped B a) (forestLaw (treeLaw a) c).toMeasure) :
    let Z := fun ω => counts a (array X ω)
    let C := fun ω => expected B a (w.child u (Z ω) i)
    let Y := fun ω => capped B a (Forest.row (array X ω) i
      (w.reserve u (Z ω) i) (w.child u (Z ω) i))
    Integrable C μ ∧ Integrable Y μ ∧ (∫ ω, C ω ∂μ) = ∫ ω, Y ω ∂μ := by
  intro Z C Y
  have : Nonempty Tree := ⟨Forest.Tree.node []⟩
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let f := fun t : Tree => (generation a [t]).length
  have hf : Measurable f := measurable_of_countable _
  let S := range (2*m+1) ×ˢ range (2*m+1)
  let G := fun p : ℕ × ℕ => {ω | Z ω ∈ w.allocationEvent u i p.1 p.2}
  have hG : ∀ p, MeasurableSet (G p) := fun p => w.measurable_allocation hm hf u i p.1 p.2
  let V := fun b c ω => capped B a (Forest.row (array X ω) i b c)
  have hV : ∀ b ω, V b 0 ω = 0 := by simp [V, Forest.row, capped_empty hB]
  have hC : C = fun ω => ∑ p ∈ S, (G p).indicator (fun _ => expected B a p.2) ω :=
    w.allocation_sum (w.tolerance_le hu) hi Z (fun _ c _ => expected B a c)
      (fun _ _ => expected_zero hB a)
  have hY : Y = fun ω => ∑ p ∈ S, (G p).indicator (V p.1 p.2) ω :=
    w.allocation_sum (w.tolerance_le hu) hi Z V hV
  have hci : ∀ p ∈ S, Integrable ((G p).indicator (fun _ => expected B a p.2)) μ :=
    fun p _ => (integrable_const _).indicator (hG p)
  have hyi : ∀ p ∈ S, Integrable ((G p).indicator (V p.1 p.2)) μ :=
    fun p _ => ((hrow p.1 p.2).integrable_comp (hint p.2)).indicator (hG p)
  rw [hC, hY]
  refine ⟨integrable_finsetSum _ hci, integrable_finsetSum _ hyi, ?_⟩
  rw [integral_finsetSum _ hci, integral_finsetSum _ hyi]
  refine sum_congr rfl fun p _ => ?_
  have havg : (∫ ω, V p.1 p.2 ω ∂μ) = expected B a p.2 :=
    (hrow p.1 p.2).integral_comp (hint p.2).aestronglyMeasurable
  rw [integral_indicator_const _ (hG p), smul_eq_mul, ← havg]
  have hs : Measurable (fun t : Fin p.2 → Tree => capped B a (List.ofFn t).reverse) :=
    measurable_of_countable _
  have he := w.allocation_integral hu hi p.1 p.2 hm hind
    (fun j l => (hl j).identDistrib (hl l)) hf (allocated i p.1 p.2) hs
  unfold V
  simp_rw [row_eq_ofFn]
  exact he.symm

/-- The sum of child caps is the cap for the stacked forest. -/
theorem capped_child_scores_le_stack (a : ℕ) (B : ℝ) (x : Grid → Tree) (hu : u ≤ m) :
    (∑ i ∈ range k, capped B a (Forest.row x i (w.reserve u (counts a x) i)
      (w.child u (counts a x) i))) ≤ capped B (k*a) (stack a x 0 k m) := by
  unfold capped
  refine le_min ?_ ?_
  · refine le_trans (b := ∑ _ ∈ range k, (a : ℝ) * B) (sum_le_sum fun _ _ => min_le_left _ _) ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  · refine le_trans (sum_le_sum fun _ _ => min_le_right _ _) ?_
    exact_mod_cast w.child_scores_le_stack a x hu

/-- A split gives a lower bound on the expected capped forest score. The
expected child scores use the random sizes chosen by the entire transcript. -/
theorem expected_child_scores_le_stack (hB : 0 ≤ B) (hu : u ≤ m / (100 * (k : ℝ)))
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p, HasLaw (X p) (treeLaw a).toMeasure μ)
    (hrow : ∀ i b c, HasLaw (fun ω => Forest.row (array X ω) i b c)
      (forestLaw (treeLaw a) c).toMeasure μ)
    (hint : ∀ c, Integrable (capped B a) (forestLaw (treeLaw a) c).toMeasure)
    (hstack : Integrable (fun ω => capped B (k*a) (stack a (array X ω) 0 k m)) μ) :
    (∫ ω, ∑ i ∈ range k, expected B a (w.child u (counts a (array X ω)) i) ∂μ) ≤
      ∫ ω, capped B (k*a) (stack a (array X ω) 0 k m) ∂μ := by
  let Z := fun ω => counts a (array X ω)
  let C := fun i ω => expected B a (w.child u (Z ω) i)
  let Y := fun i ω => capped B a (Forest.row (array X ω) i
    (w.reserve u (Z ω) i) (w.child u (Z ω) i))
  have he : ∀ i ∈ range k, Integrable (C i) μ ∧ Integrable (Y i) μ ∧
      (∫ ω, C i ω ∂μ) = ∫ ω, Y i ω ∂μ :=
    fun i hi => w.allocated_score_eq hB hu (mem_range.mp hi) hm hind hl (hrow i) hint
  have hci := fun i hi => (he i hi).1
  have hyi := fun i hi => (he i hi).2.1
  change (∫ ω, ∑ i ∈ range k, C i ω ∂μ) ≤ _
  rw [integral_finsetSum _ hci, sum_congr rfl (fun i hi => (he i hi).2.2),
    ← integral_finsetSum _ hyi]
  exact integral_mono (integrable_finsetSum _ hyi) hstack
    (fun ω => w.capped_child_scores_le_stack a B (array X ω) (w.tolerance_le hu))

end KiwiLean.P5a.Query.Window
