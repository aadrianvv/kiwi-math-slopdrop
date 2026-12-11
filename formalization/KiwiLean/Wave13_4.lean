import KiwiLean.Wave13_4.Inversions
import KiwiLean.Wave13_4.WalkTransfer

/-! Wave 13.4: algebraicity and an exact finite transfer formula for sortable inversion sequences. -/

open Finset Matrix
open scoped PowerSeries RatFunc LaurentSeries
namespace KiwiLean.Wave13_4

abbrev BlockCodes (k n : ℕ) :=
  {z : ℕ × List PopBlock // (∀ b ∈ z.2, b.Valid k) ∧
    InversionFrom 0 (blocksInversion z.1 z.2) ∧ (blocksInversion z.1 z.2).length = n}

/-- The degree-n model uses actual lists, not arbitrary chosen block data. -/
noncomputable def sortableInversions (k n : ℕ) : Finset (List ℕ) := by
  classical
  exact (Finset.univ.image (fun f : Fin n → Fin n => List.ofFn (fun j => (f j).val))).filter
    (fun w => InversionFrom 0 w ∧ PopSortable k w)

theorem mem_sortableInversions_iff (k n : ℕ) (w : List ℕ) :
    w ∈ sortableInversions k n ↔ w.length = n ∧ InversionFrom 0 w ∧ PopSortable k w := by
  classical
  rw [sortableInversions, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f,_,rfl⟩,hi,hs⟩
    exact ⟨by simp,hi,hs⟩
  · rintro ⟨hn,hi,hs⟩
    subst n
    let f : Fin w.length → Fin w.length := fun i =>
      ⟨w.get i, lt_of_le_of_lt (by simpa using (inversionFrom_iff_index 0 w).mp hi i) i.isLt⟩
    exact ⟨⟨f,Finset.mem_univ _,List.ofFn_get _⟩,hi,hs⟩

theorem mem_sortableInversions_iff_execution (k n : ℕ) (w : List ℕ) :
    w ∈ sortableInversions k n ↔ w.length = n ∧
      (∀ i : Fin w.length, w.get i ≤ i.val) ∧
      ∃ out, PopExecution k w [] out ∧ out.Pairwise (· ≤ ·) := by
  rw [mem_sortableInversions_iff, inversionFrom_iff_index, pop_sortable_iff_execution]
  simp only [Nat.zero_add]

noncomputable def blocksWordsEquiv (k n : ℕ) :
    BlockCodes k n ≃ ↥(acceptedWords k n) :=
  Equiv.ofBijective
    (fun z => ⟨blocksEncoding z.val.1 z.val.2,
      (mem_acceptedWords_iff _ _ _).mpr ⟨(blocksEncoding_grade _ _).trans z.property.2.2,
        blocks_inversion.mp z.property.2.1, blocks_accepts z.property.1⟩⟩)
    ⟨fun x y h => by
      obtain ⟨hq,hb⟩ := blocksEncoding_inj x.property.1 y.property.1 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext hq hb),
    fun w => by
      obtain ⟨hn,hh,ha⟩ := (mem_acceptedWords_iff _ _ _).mp w.property
      obtain ⟨q,bs,hw,hv⟩ := automaton_blocks w.val ha
      change w.val = blocksEncoding q bs at hw
      rw [hw] at hh hn
      exact ⟨⟨(q,bs),hv,blocks_inversion.mpr hh,(blocksEncoding_grade _ _).symm.trans hn⟩,
        Subtype.ext hw.symm⟩⟩

noncomputable def blocksInversionEquiv (k n : ℕ) (hk : 0 < k) :
    BlockCodes k n ≃ ↥(sortableInversions k n) :=
  Equiv.ofBijective
    (fun z => ⟨blocksInversion z.val.1 z.val.2,
      (mem_sortableInversions_iff _ _ _).mpr ⟨z.property.2.2,z.property.2.1,
        blocksInversion_sortable hk z.property.1⟩⟩)
    ⟨fun x y h => by
      obtain ⟨hq,hb⟩ := blocksInversion_inj x.property.1 y.property.1 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext hq hb),
    fun w => by
      obtain ⟨hn,hi,hs⟩ := (mem_sortableInversions_iff _ _ _).mp w.property
      obtain ⟨q,bs,he,hv⟩ := blocksInversion_exists hs hi
      exact ⟨⟨(q,bs),hv,he ▸ hi,(congrArg List.length he).trans hn⟩,Subtype.ext he⟩⟩

/-- Weight-preserving bijection from actual accepted walk words to the
ordinary pop-stack-sortable inversion sequences of the same degree. -/
noncomputable def inversionWalkEquiv (k n : ℕ) (hk : 0 < k) :
    ↥(acceptedWords k n) ≃ ↥(sortableInversions k n) :=
  (blocksWordsEquiv k n).symm.trans (blocksInversionEquiv k n hk)

theorem sortable_count_eq_walk_count (k n : ℕ) (hk : 0 < k) :
    (sortableInversions k n).card = (acceptedWords k n).card := by
  have H := (Fintype.card_congr (inversionWalkEquiv k n hk)).symm
  simpa only [Fintype.card_coe] using H

noncomputable def sortableSeries (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ((sortableInversions k n).card : ℚ))

theorem sortableSeries_eq (k : ℕ) (hk : 0 < k) :
    sortableSeries k = actualAcceptedSeries k := by
  apply PowerSeries.ext
  intro n
  simp [sortableSeries,actualAcceptedSeries,sortable_count_eq_walk_count k n hk]

/-- Wave 13.4: algebraicity at every fixed positive ordinary pop-stack
depth, for the actual bounded-depth sortable inversion sequences. -/
theorem sortableSeries_algebraic (k : ℕ) (hk : 0 < k) :
    IsAlgebraic (RatFunc ℚ) (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (sortableSeries k)) := by
  rw [sortableSeries_eq k hk]
  exact actualAcceptedSeries_algebraic k

/-- The explicit transfer formula with the actual excursion matrix. -/
theorem sortableSeries_transfer (k : ℕ) (hk : 0 < k) :
    let E := actualTransfer (k:=k) true
    let U := PowerSeries.C.mapMatrix (transitionMatrix k true)
    sortableSeries k = ∑ t ∈ acceptedStates k,
      ((1 - (PowerSeries.X : ℚ⟦X⟧) • (E * U))⁻¹ * E) PopState.initial t := by
  intro E U
  rw [sortableSeries_eq k hk, actualAcceptedSeries_eq]
  have h := prefix_matrix_formula (transitionMatrix k true) _ _ (prefixTransfer_eq k)
  rw [h]

/-- The graded excursion equation determines its matrix uniquely, so the
transfer formula uses a finite recursive specification independent of any
enumeration of sortable input lists. -/
theorem excursion_eq_unique (k : ℕ) (E : Matrix (PopState k) (PopState k) ℚ⟦X⟧)
    (hE : E = 1 + (PowerSeries.X : ℚ⟦X⟧) •
      (PowerSeries.C.mapMatrix (transitionMatrix k true) * E *
        PowerSeries.C.mapMatrix (transitionMatrix k false) * E)) :
    E = actualTransfer true := by
  classical
  let U := transitionMatrix k true
  let D := transitionMatrix k false
  let a := slotEval (1 : Matrix (PopState k) (PopState k) ℚ) 0
  let c (x : MatrixSlot (PopState k)) u v := match x with
    | .inl (i,j) => eQuadratic U D i j u v
    | .inr _ => 0
  have H (B : Matrix (PopState k) (PopState k) ℚ⟦X⟧)
      (hB : B = 1 + (PowerSeries.X : ℚ⟦X⟧) •
        (PowerSeries.C.mapMatrix U * B * PowerSeries.C.mapMatrix D * B)) :
      ∀ x, slotEval B 0 x = PowerSeries.C (a x) + PowerSeries.X *
        ∑ u, ∑ v, PowerSeries.C (c x u v) * slotEval B 0 u * slotEval B 0 v := by
    rintro (⟨i,j⟩ | ⟨i,j⟩)
    · change B i j = _ + _ * (∑ u, ∑ v, PowerSeries.C (eQuadratic U D i j u v) *
        slotEval B 0 u * slotEval B 0 v)
      rw [eQuadratic_apply]
      have h := congrFun (congrFun hB i) j
      simpa [a,slotEval,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using h
    · simp [c,a,slotEval]
  have h := quadratic_series_unique a c _ _ (H E hE) (H (actualTransfer true) (excursionTransfer_eq k))
  exact Matrix.ext fun i j => congrFun h (.inl (i,j))

end KiwiLean.Wave13_4

#print axioms KiwiLean.Wave13_4.sortableSeries_algebraic
#print axioms KiwiLean.Wave13_4.sortableSeries_transfer
#print axioms KiwiLean.Wave13_4.excursion_eq_unique
