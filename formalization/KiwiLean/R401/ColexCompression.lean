module

public import KiwiLean.R401.WeightedColexSlices
public import KiwiLean.R401.ColexCompressionCapacity
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# R401 §5: selecting the actual compressed colex prefix

Select the q-th high-weight term. The initial x_m blocks form an
available lower segment of the high-weight terms because failure to
belong is detected by the largest m factors. Their weight-l capacity
is the ordinary block capacity on the non-y alphabet. The chosen
cutoff lies in these blocks. Below m use the actual lower shadows of
its top-m prefix; above and at m keep the total exactly q.

This proves the discrete compression of a numerical certificate,
independently of either the Hilbert growth theorem or an apolar
construction.
-/

namespace KiwiLean.R401.ColexCompression

open scoped BigOperators
open ColexShadow Monomial WeightedColexSlices ColexCompressionCapacity

noncomputable section

variable {v l m D : ℕ}

/-- Count terms of the given weight inside a finite family. -/
def weightCount (A : Finset (Monomial (v+1) D)) (l : ℕ) : ℕ :=
  (A.filter (fun w => w.weight = l)).card

/-- The prefix ending at the specified actual monomial, including it. -/
def cutoffPrefix {k : ℕ} (T : Monomial v k) : Finset (Monomial v k) :=
  initialPrefix v k (position T + 1)

@[simp] theorem mem_cutoffPrefix {k : ℕ} {T w : Monomial v k} :
    w ∈ cutoffPrefix T ↔ w ≤ T := by
  rw [cutoffPrefix, mem_initialPrefix, Nat.lt_succ_iff]
  exact (enumeration v k).symm.le_iff_le

/-- Any family whose intersection with the weight-l stratum corresponds
to an ordinary family has exactly that family's degree-l cardinality. -/
theorem weightCount_eq_of_mem_weightTerm (lD : l ≤ D)
    (A : Finset (Monomial (v+1) D)) (B : Finset (Monomial v l))
    (correspond : ∀ w : Monomial v l, weightTerm lD w ∈ A ↔ w ∈ B) :
    weightCount A l = B.card := by
  classical
  let e : B ≃ (A.filter (fun w => w.weight=l)) :=
    { toFun := fun w => ⟨weightTerm lD w.val,
        Finset.mem_filter.mpr ⟨(correspond w.val).2 w.property,weightTerm_weight lD w.val⟩⟩
      invFun := fun w =>
        ⟨unshiftTop lD w.val (Finset.mem_filter.mp w.property).2.ge,(correspond _).1 (by
          rw [weightTerm_unshiftTop _ _ (Finset.mem_filter.mp w.property).2]
          exact (Finset.mem_filter.mp w.property).1)⟩
      left_inv := fun w => by
        apply Subtype.ext
        exact unshiftTop_weightTerm lD w.val
      right_inv := fun w => by
        apply Subtype.ext
        exact weightTerm_unshiftTop lD w.val (Finset.mem_filter.mp w.property).2 }
  simpa only [weightCount, Fintype.card_coe] using (Fintype.card_congr e).symm

theorem weight_le_degree (w : Monomial v D) : w.weight ≤ D := by
  simpa only [weight, Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter (fun i => w.factor i ≠ 0)))

/-- Counting high-weight terms by their actual disjoint weight strata. -/
theorem card_high_eq_sum_weightCount (A : Finset (Monomial (v+1) D)) (m : ℕ) :
    (A.filter (fun w => m ≤ w.weight)).card = ∑ l ∈ Finset.Icc m D, weightCount A l := by
  classical
  let H := A.filter (fun w => m ≤ w.weight)
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := @weight (v+1) D) (s := H) (t := Finset.Icc m D)
    (fun w hw => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hw).2,weight_le_degree w⟩)
  change H.card = _
  rw [partition]
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  ext w
  simp only [H,Finset.mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ (Finset.mem_Icc.mp hl).1⟩,h.2⟩⟩

/-- The real first blocks, restricted to high weight. The anchor is the
first missing block index in the non-y alphabet. -/
def highCandidates (mD : m ≤ D) (anchor : Monomial v m) : Finset (Monomial (v+1) D) :=
  Finset.univ.filter (fun w => m ≤ w.weight ∧ largestFactors mD w < shiftLetters anchor)

theorem mem_highCandidates (mD : m ≤ D) (anchor : Monomial v m) (w : Monomial (v+1) D) :
    w ∈ highCandidates mD anchor ↔ m ≤ w.weight ∧ largestFactors mD w < shiftLetters anchor := by
  simp [highCandidates]

theorem weightCount_highCandidates (ml : m ≤ l) (lD : l ≤ D) (anchor : Monomial v m) :
    weightCount (highCandidates (ml.trans lD) anchor) l =
      blockCapacity (v := v) ml (position anchor) := by
  apply weightCount_eq_of_mem_weightTerm lD
  intro w
  rw [mem_highCandidates, weightTerm_weight, and_iff_right ml, mem_liftedBlocks, mem_initialPrefix]
  exact (high_weight_largest_lt_iff ml lD anchor w).trans position_lt_iff.symm

/-- In any finite ordered family the q-th term cuts off exactly q terms. -/
theorem exists_cutoff_of_card {α : Type*} [LinearOrder α] (P : Finset α) {q : ℕ}
    (positive : 0 < q) (room : q ≤ P.card) :
    ∃ t ∈ P, (P.filter (fun w => w ≤ t)).card = q := by
  classical
  let e : Fin P.card ≃o P := monoEquivOfFin P (Fintype.card_coe P)
  let b : Fin P.card := ⟨q-1,by omega⟩
  let t := e b
  refine ⟨t.val,t.property,?_⟩
  let f : {i : Fin P.card // i ≤ b} ≃ (P.filter (fun w => w ≤ t.val)) :=
    { toFun := fun i => ⟨(e i.val).val,Finset.mem_filter.mpr ⟨(e i.val).property,e.monotone i.property⟩⟩
      invFun := fun w => ⟨e.symm ⟨w.val,(Finset.mem_filter.mp w.property).1⟩,by
        apply e.le_iff_le.mp
        rw [OrderIso.apply_symm_apply]
        exact (Finset.mem_filter.mp w.property).2⟩
      left_inv := fun i => by
        apply Subtype.ext
        exact e.symm_apply_apply i.val
      right_inv := fun w => by
        apply Subtype.ext
        exact congrArg (fun z : P => z.val)
          (e.apply_symm_apply ⟨w.val,(Finset.mem_filter.mp w.property).1⟩) }
  rw [← Fintype.card_coe,← Fintype.card_congr f,Fintype.card_subtype]
  rw [show Finset.univ.filter (fun i : Fin P.card => i ≤ b) = Finset.Iic b by ext; simp,
    Fin.card_Iic]
  dsimp [b]
  omega

/-- The endpoint determined by the q-th high term, with precisely the
two weight inequalities required in the numerical cost and gain. -/
structure CompressedPrefix (v D m : ℕ) (x : ℕ → ℕ) where
  cutoff : Monomial (v+1) D
  cutoffHigh : m ≤ cutoff.weight
  low : ∀ l, l ≤ m → weightCount (cutoffPrefix cutoff) l ≤ x l
  high : (∑ l ∈ Finset.Icc m D, weightCount (cutoffPrefix cutoff) l) =
    ∑ l ∈ Finset.Icc m D, x l

/-- Exact positive-weight compression: a cutoff exists in the first
x_m blocks, all lower counts can only decrease, and the total high
weight count is unchanged. -/
theorem exists_compressedPrefix (mPos : 0 < m) (mD : m ≤ D)
    (x : ℕ → ℕ) (zero : x 0 = 1) (room : x m < Fintype.card (Monomial v m))
    (growth : ∀ l, 0 < l → l < D → x (l+1) ≤ macaulayRaise l (x l))
    (highPositive : 0 < ∑ l ∈ Finset.Icc m D, x l) :
    Nonempty (CompressedPrefix v D m x) := by
  classical
  let q := ∑ l ∈ Finset.Icc m D, x l
  let anchor : Monomial v m := enumeration v m ⟨x m,room⟩
  have anchorPosition : position anchor = x m := by
    change (((enumeration v m).symm (enumeration v m ⟨x m,room⟩)).val) = x m
    rw [OrderIso.symm_apply_apply]
  let W := highCandidates mD anchor
  have allHigh : W.filter (fun w => m ≤ w.weight) = W := by
    ext w
    simp only [W,mem_highCandidates,Finset.mem_filter]
    aesop
  have candidateCount := card_high_eq_sum_weightCount W m
  rw [allHigh] at candidateCount
  have qRoom : q ≤ W.card := by
    rw [candidateCount]
    apply Finset.sum_le_sum
    intro l hl
    obtain ⟨ml,lD⟩ := Finset.mem_Icc.mp hl
    rw [show weightCount W l = blockCapacity (v := v) ml (x m) by
      change weightCount (highCandidates (ml.trans lD) anchor) l = _
      rw [weightCount_highCandidates ml lD,anchorPosition]]
    exact profile_le_blockCapacity mPos x room.le growth l ml lD
  obtain ⟨T,inW,truncated⟩ := exists_cutoff_of_card W highPositive qRoom
  obtain ⟨Tweight, Tblock⟩ := (mem_highCandidates mD anchor T).mp inW
  let A := cutoffPrefix T
  let topBlock := unshiftTop mD T Tweight
  let B := cutoffPrefix topBlock
  have topBefore : topBlock < anchor := by
    change unshiftTop mD T Tweight < anchor
    rw [← shiftLetters_lt_iff, shiftLetters_unshiftTop]
    exact Tblock
  have Bbelow : B ⊆ initialPrefix v m (x m) := by
    intro w hw
    rw [mem_initialPrefix,← anchorPosition,position_lt_iff]
    exact (mem_cutoffPrefix.mp hw).trans_lt topBefore
  have Bcard : B.card ≤ x m := (Finset.card_le_card Bbelow).trans_eq (card_initialPrefix room.le)
  have BLower : IsLowerSet (B : Set (Monomial v m)) := initialPrefix_lower _ _ _
  have low : ∀ l, l ≤ m → weightCount A l ≤ x l := by
    intro l lm
    have count : weightCount A l = (lowerShadowFinset l B).card := by
      apply weightCount_eq_of_mem_weightTerm (lm.trans mD)
      intro w
      change weightTerm (lm.trans mD) w ∈ cutoffPrefix T ↔ w ∈ lowerShadowFinset l (cutoffPrefix topBlock)
      rw [mem_cutoffPrefix, low_weight_le_iff_shadow lm mD T Tweight, mem_lowerShadowFinset]
      constructor
      · rintro ⟨u,hu,div⟩
        exact ⟨u,mem_cutoffPrefix.mpr (Set.mem_Iic.mp hu),div⟩
      · rintro ⟨u,hu,div⟩
        exact ⟨u,Set.mem_Iic.mpr (mem_cutoffPrefix.mp hu),div⟩
    rw [count]
    exact lower_shadow_le_profile B BLower x zero Bcard
      (fun l positive lm => growth l positive (lm.trans_le mD)) l lm
  have highSame : A.filter (fun w => m ≤ w.weight) = W.filter (fun w => w ≤ T) := by
    ext w
    simp only [A,W,Finset.mem_filter,mem_cutoffPrefix,mem_highCandidates]
    constructor
    · rintro ⟨before,high⟩
      exact ⟨⟨high,(largestFactors_mono mD before).trans_lt Tblock⟩,before⟩
    · rintro ⟨⟨high,_⟩,before⟩
      exact ⟨before,high⟩
  have high := card_high_eq_sum_weightCount A m
  rw [highSame,truncated] at high
  exact ⟨⟨T,Tweight,low,high.symm⟩⟩

end

end KiwiLean.R401.ColexCompression
