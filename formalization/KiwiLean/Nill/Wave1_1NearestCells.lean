import KiwiLean.Nill.Wave1_1LatticeCells
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Set.Finite.Lemmas

open Set MeasureTheory

namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E]
variable {L : Type*} [LinearOrder L]

def nearestCell (c : L → E) (i : L) : Set E :=
  {x | (∀ j, dist x (c i) ≤ dist x (c j)) ∧
    ∀ j, j < i → dist x (c i) < dist x (c j)}

theorem nearestCell_measurable [Countable L] [MeasurableSpace E] [BorelSpace E]
    (c : L → E) (i : L) : MeasurableSet (nearestCell c i) := by
  change MeasurableSet ({x | ∀ j, dist x (c i) ≤ dist x (c j)} ∩
    {x | ∀ j, j < i → dist x (c i) < dist x (c j)})
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j =>
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet)
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j < i
    · simpa only [h, true_implies, id_eq] using
        (isOpen_lt (continuous_id.dist (continuous_const (y := c i)))
          (continuous_id.dist (continuous_const (y := c j)))).measurableSet
    · simp [h]

theorem nearestCell_disjoint (c : L → E) {i j : L} (hij : i ≠ j) :
    Disjoint (nearestCell c i) (nearestCell c j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.1 j)) (hj.2 i h)
  · exact (not_lt_of_ge (hj.1 i)) (hi.2 j h)

theorem nearestCell_cover [Nonempty L] (c : L → E)
    (hfinite : ∀ (x : E) (R : ℝ), {i | dist x (c i) ≤ R}.Finite)
    (x : E) : ∃ i, x ∈ nearestCell c i := by
  classical
  let b : L := Classical.choice inferInstance
  let S : Set L := {i | dist x (c i) ≤ dist x (c b)}
  have hS : S.Finite := hfinite _ _
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image S (fun i => dist x (c i)) hS
    ⟨b, by change dist x (c b) ≤ dist x (c b); exact le_rfl⟩
  have hk' : dist x (c k) ≤ dist x (c b) := hk
  let T : Set L := {i | dist x (c i) = dist x (c k)}
  have hT : T.Finite := hS.subset (fun i hi => (show dist x (c i) = _ from hi).le.trans hk')
  obtain ⟨i, hi, hleast⟩ := Set.exists_min_image T id hT ⟨k, rfl⟩
  have hi' : dist x (c i) = dist x (c k) := hi
  have hglobal (j : L) : dist x (c i) ≤ dist x (c j) := by
    rw [hi']
    by_cases hj : j ∈ S
    · exact hmin j hj
    · exact hk'.trans (le_of_not_ge hj)
  refine ⟨i, hglobal, fun j hj => ?_⟩
  apply lt_of_le_of_ne (hglobal j)
  intro he
  exact (not_le_of_gt hj) (hleast j (by change dist x (c j) = _; rw [← he, hi']))

theorem nearestCell_radius (c : L → E) (R : ℝ)
    (hcover : ∀ x, ∃ j, dist x (c j) ≤ R) {i : L} {x : E}
    (hx : x ∈ nearestCell c i) : dist x (c i) ≤ R := by
  obtain ⟨j, hj⟩ := hcover x
  exact (hx.1 j).trans hj


section
variable [AddCommGroup L]

/-- Shifting both the index and the evaluation point preserves the chosen
nearest-cell relation. The tie-breaking order is translation invariant. -/
theorem nearestCell_add_iff (c : L →+ E)
    (horder : ∀ a b t : L, a + t < b + t ↔ a < b)
    (i t : L) (x : E) :
    x + c t ∈ nearestCell c (i + t) ↔ x ∈ nearestCell c i := by
  have hdist (j : L) : dist (x + c t) (c (j + t)) = dist x (c j) := by
    rw [map_add, dist_eq_norm, dist_eq_norm]; congr 1; abel
  constructor
  · intro hx
    constructor
    · intro j
      simpa only [hdist] using hx.1 (j + t)
    · intro j hj
      simpa only [hdist] using hx.2 (j + t) ((horder j i t).mpr hj)
  · intro hx
    constructor
    · intro j
      have hj : j - t + t = j := sub_add_cancel j t
      rw [← hj, hdist, hdist]
      exact hx.1 (j - t)
    · intro j hj
      have hej : j - t + t = j := sub_add_cancel j t
      have hj' : j - t < i := (horder (j - t) i t).mp (by rwa [hej])
      rw [← hej, hdist, hdist]
      exact hx.2 (j - t) hj'

/-- The tie-broken nearest cell of zero is an actual fundamental domain. -/
theorem nearestCell_fundamental [Countable L] [MeasurableSpace E] [BorelSpace E]
    [AddAction L E] (μ : Measure E) (c : L →+ E)
    (haction : ∀ (g : L) (x : E), g +ᵥ x = x + c g)
    (horder : ∀ a b t : L, a + t < b + t ↔ a < b)
    (hfinite : ∀ (x : E) (R : ℝ), {i | dist x (c i) ≤ R}.Finite) :
    IsAddFundamentalDomain L (nearestCell c 0) μ := by
  apply IsAddFundamentalDomain.mk' (nearestCell_measurable c 0).nullMeasurableSet
  intro x
  have htrans (g : L) : g +ᵥ x ∈ nearestCell c 0 ↔ x ∈ nearestCell c (-g) := by
    simpa only [neg_add_cancel, haction] using nearestCell_add_iff c horder (-g) g x
  obtain ⟨i, hi⟩ := nearestCell_cover c hfinite x
  refine ⟨-i, (htrans (-i)).mpr (by simpa only [neg_neg] using hi), ?_⟩
  intro g hg
  have hgi : -g = i := by
    by_contra h
    exact Set.disjoint_left.mp (nearestCell_disjoint c h) ((htrans g).mp hg) hi
  simpa only [neg_neg] using congrArg Neg.neg hgi

open scoped Pointwise ENNReal in
/-- The counting sandwich using actual nearest cells, calibrated against any
known fundamental domain of measure one. -/
theorem nearestCell_count_sandwich [Countable L] [MeasurableSpace E] [BorelSpace E]
    [Module ℝ E] [AddAction L E] [MeasurableConstVAdd L E]
    (μ : Measure E) [VAddInvariantMeasure L E μ] (c : L →+ E)
    (haction : ∀ (g : L) (x : E), g +ᵥ x = x + c g)
    (hpres : ∀ g : L, MeasurePreserving (fun x : E => g +ᵥ x) μ μ)
    (horder : ∀ a b t : L, a + t < b + t ↔ a < b)
    (hfinite : ∀ (x : E) (R : ℝ), {i | dist x (c i) ≤ R}.Finite)
    (tile : Set E) (htile : IsAddFundamentalDomain L tile μ) (hunit : μ tile = 1)
    (K : Set E) (counted : Finset L) (R δ : ℝ)
    (hK : Convex ℝ K) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcounted : ∀ i, i ∈ counted ↔ c i ∈ K)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ R)
    (hball : ∀ v : E, ‖v‖ ≤ R → v ∈ δ • K) :
    μ ((1 - δ) • K) ≤ (counted.card : ℝ≥0∞) ∧
      (counted.card : ℝ≥0∞) ≤ μ ((1 + δ) • K) := by
  have hu := (nearestCell_fundamental μ c haction horder hfinite)
  have hzero : μ (nearestCell c 0) = 1 := (hu.measure_eq htile).trans hunit
  refine lattice_cell_sandwich c (nearestCell c) μ K counted δ hK hδ hδ₁
    hcounted (nearestCell_cover c hfinite) ?_ (nearestCell_measurable c) ?_ ?_
  · intro i x hx
    have h := nearestCell_radius c R hcover hx
    rw [dist_eq_norm] at h
    refine ⟨hball _ h, hball _ ?_⟩
    rw [← norm_neg, neg_sub]
    exact h
  · intro i hi j hj hij
    exact nearestCell_disjoint c hij
  · intro i
    have hpre : (fun x : E => i +ᵥ x) ⁻¹' nearestCell c i = nearestCell c 0 := by
      ext x
      simpa only [mem_preimage, zero_add, haction] using nearestCell_add_iff c horder 0 i x
    have heq := (hpres i).measure_preimage (nearestCell_measurable c i).nullMeasurableSet
    rw [hpre, hzero] at heq
    exact heq.symm

end

#print axioms nearestCell_measurable
#print axioms nearestCell_cover
#print axioms nearestCell_add_iff
#print axioms nearestCell_fundamental
#print axioms nearestCell_count_sandwich
end KiwiLean.Wave1_1

