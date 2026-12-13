import KiwiLean.P5a.SpreadStack
import KiwiLean.P5a.SimpleLower

/-! Any bounded, nonnegative preorder reward satisfying the stacking
axioms inherits the existing nested-query lower bound from its
ordinary root baseline. -/
noncomputable section
namespace KiwiLean.P5a.Query.Window

open Forest Forest.Spread Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a k m h i : ℕ}
    {δ u : ℝ} (P : Pay) (w : Window k m h δ) {X : Grid → Ω → Tree}

omit [MeasurableSpace Ω] in
private theorem row_sum_pay (hu : u ≤ m) (hi : i < k) (Z : Ω → Grid → ℕ)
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
theorem allocated_pay_eq (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k)
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p, HasLaw (X p) (treeLaw a).toMeasure μ)
    (hrow : ∀ b c, HasLaw (fun ω => Forest.row (array X ω) i b c)
      (forestLaw (treeLaw a) c).toMeasure μ)
    (hint : ∀ c, Integrable (P.val a) (forestLaw (treeLaw a) c).toMeasure) :
    let Z := fun ω => counts a (array X ω)
    let C := fun ω => P.average a (w.child u (Z ω) i)
    let Y := fun ω => P.val a (Forest.row (array X ω) i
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
  let V := fun b c ω => P.val a (Forest.row (array X ω) i b c)
  have hV : ∀ b ω, V b 0 ω = 0 := by simp [V, Forest.row, P.empty]
  have hC : C = fun ω => ∑ p ∈ S, (G p).indicator (fun _ => P.average a p.2) ω :=
    w.row_sum_pay (w.tolerance_le hu) hi Z (fun _ c _ => P.average a c)
      (fun _ _ => P.average_zero a)
  have hY : Y = fun ω => ∑ p ∈ S, (G p).indicator (V p.1 p.2) ω :=
    w.row_sum_pay (w.tolerance_le hu) hi Z V hV
  have hci : ∀ p ∈ S, Integrable ((G p).indicator (fun _ => P.average a p.2)) μ :=
    fun p _ => (integrable_const _).indicator (hG p)
  have hyi : ∀ p ∈ S, Integrable ((G p).indicator (V p.1 p.2)) μ :=
    fun p _ => ((hrow p.1 p.2).integrable_comp (hint p.2)).indicator (hG p)
  rw [hC, hY]
  refine ⟨integrable_finsetSum _ hci, integrable_finsetSum _ hyi, ?_⟩
  rw [integral_finsetSum _ hci, integral_finsetSum _ hyi]
  refine sum_congr rfl fun p _ => ?_
  have havg : (∫ ω, V p.1 p.2 ω ∂μ) = P.average a p.2 :=
    (hrow p.1 p.2).integral_comp (hint p.2).aestronglyMeasurable
  rw [integral_indicator_const _ (hG p), smul_eq_mul, ← havg]
  have hs : Measurable (fun t : Fin p.2 → Tree => P.val a (List.ofFn t).reverse) :=
    measurable_of_countable _
  have he := w.allocation_integral hu hi p.1 p.2 hm hind
    (fun j l => (hl j).identDistrib (hl l)) hf (allocated i p.1 p.2) hs
  unfold V
  simp_rw [row_eq_ofFn]
  exact he.symm

/-- A split gives a lower bound on the expected capped forest score. The
expected child scores use the random sizes chosen by the entire transcript. -/
theorem expected_pays_le_stack (hu : u ≤ m / (100 * (k : ℝ)))
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p, HasLaw (X p) (treeLaw a).toMeasure μ)
    (hrow : ∀ i b c, HasLaw (fun ω => Forest.row (array X ω) i b c)
      (forestLaw (treeLaw a) c).toMeasure μ)
    (hint : ∀ c, Integrable (P.val a) (forestLaw (treeLaw a) c).toMeasure)
    (hstack : Integrable (fun ω => P.val (k*a) (stack a (array X ω) 0 k m)) μ) :
    (∫ ω, ∑ i ∈ range k, P.average a (w.child u (counts a (array X ω)) i) ∂μ) ≤
      ∫ ω, P.val (k*a) (stack a (array X ω) 0 k m) ∂μ := by
  let Z := fun ω => counts a (array X ω)
  let C := fun i ω => P.average a (w.child u (Z ω) i)
  let Y := fun i ω => P.val a (Forest.row (array X ω) i
    (w.reserve u (Z ω) i) (w.child u (Z ω) i))
  have he : ∀ i ∈ range k, Integrable (C i) μ ∧ Integrable (Y i) μ ∧
      (∫ ω, C i ω ∂μ) = ∫ ω, Y i ω ∂μ :=
    fun i hi => allocated_pay_eq P w hu (mem_range.mp hi) hm hind hl (hrow i) hint
  have hci := fun i hi => (he i hi).1
  have hyi := fun i hi => (he i hi).2.1
  change (∫ ω, ∑ i ∈ range k, C i ω ∂μ) ≤ _
  rw [integral_finsetSum _ hci, sum_congr rfl (fun i hi => (he i hi).2.2),
    ← integral_finsetSum _ hyi]
  exact integral_mono (integrable_finsetSum _ hyi) hstack
    (fun ω => P.rows_le_stack w a (array X ω) (w.tolerance_le hu))


end KiwiLean.P5a.Query.Window

namespace KiwiLean.P5a.Forest.Spread
open Query ProbabilityTheory MeasureTheory Real Finset Filter

theorem scored_pay (P : Pay) { D δ : ℝ} {k m a h j r : ℕ}
    (w : Regime D k m a h δ) (hj : k = 2 ^ j) (hr : a = 2 ^ r) :
    Nonempty (ScoredArray w (dyadicScore (P.average) (j+r) m)
      (dyadicScore (P.average) r)) := by
  obtain ⟨Ω, space, μ, X, hm, hl, hi, hp⟩ := exists_iid Grid (treeLaw a).toMeasure
  let size := fun t : Tree => (generation a [t]).length
  have hs : Measurable size := measurable_of_countable _
  let Z := fun p => size ∘ X p
  have hz : iIndepFun Z μ := hi.comp (fun _ => size) (fun _ => hs)
  have hmz : ∀ p, Measurable (Z p) := fun p => hs.comp (hm p)
  have hlz (p : Grid) (l : ℕ) : μ.real {ω | Z p ω = l} = generationMass a l := by
    exact ((hl p).measureReal_eq (p := fun t => size t = l)
      (Set.to_countable _).measurableSet).trans (treeLaw_generation a l)
  have hstack := stack_law hi hm hl 0 k m
  have hint := P.integrable (k*a) m
  refine scoredArray_of_total (F := P.average) w hj hr hz hmz hlz ?_
  exact (Window.expected_pays_le_stack P w.window (show threshold k m ≤ _ from le_refl _)
    hm hi hl (row_law hi hm hl) (P.integrable a)
    (hstack.integrable_comp hint)).trans_eq (hstack.integral_comp hint.aestronglyMeasurable)


theorem comparison (P : Pay) {W : ℝ}
    (hbase : ∀ a m : ℕ, 0 < a → (m : ℝ) ≤ a * (2 * (log W) ^ (3 / 2 : ℝ)) →
      (m : ℝ) ≤ P.average a m) :
    SplitComparison W (dyadicScore P.average) where
  roots n m _ hd := by
    have hh : (m : ℝ) ≤ ((2^n : ℕ) : ℝ) * (2 * (log W) ^ (3 / 2 : ℝ)) := by
      unfold Iteration.density at hd
      rw [div_le_iff₀ (by positivity)] at hd
      simpa [mul_comm] using hd
    exact div_le_div_of_nonneg_right (hbase _ m (by positivity) hh) (by positivity)
  arrays _ _ _ _ _ _ _ _ _ w := scored_pay P w rfl rfl

theorem multiscale :
    ∃ b : ℕ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Pay, (∀ a m : ℕ, 0 < a →
        (m : ℝ) ≤ a * (2 * (log ((2:ℝ)^N)) ^ (3/2:ℝ)) → (m : ℝ) ≤ P.average a m) →
      c * (log ((2:ℝ)^N)) ^ (3/2:ℝ) * (2:ℝ)^N ≤ P.average (2^N) (b*2^N) := by
  obtain ⟨b,hb,c,hc,h⟩ := Query.eventually_split_lower
  refine ⟨b,hb,c,hc,?_⟩
  filter_upwards [h] with N hN
  intro P hp
  exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^N)).mp (hN _ (comparison P hp))

#print axioms multiscale
end KiwiLean.P5a.Forest.Spread
end