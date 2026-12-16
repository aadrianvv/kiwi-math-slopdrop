import KiwiLean.R191.EfronStein
import KiwiLean.R191.FaceSupports
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # R191 §4: almost sure general position of the actual sample

Expose one coordinate last. Uniform measure assigns zero mass to the
proper affine span of the old points. Induction over the selected indices
then gives simultaneous affine independence on all subfamilies up to
dimension plus one, and in particular rules out repeated draws.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped Classical ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

private theorem measurable_affineIndepOn (s : Finset (Fin n)) :
    MeasurableSet {u : Fin n → E | AffineIndepOn ℝ u s} := by
  have hc : Continuous (fun u : Fin n → E => fun i : s => u i) :=
    continuous_pi fun i => continuous_apply i.val
  exact (isOpen_setOfPred_affineIndependent.preimage hc).measurableSet

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem insert_preserving (ν : Measure E) [SigmaFinite ν] (i : Fin (n+1)) :
    MeasurePreserving
      (fun z : (Fin n → E) × E => (i.insertNth z.2 z.1 : Fin (n+1) → E))
      ((iid ν n).prod ν) (iid ν (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => E) (fun _ => ν) i).symm _
  exact h.comp Measure.measurePreserving_swap

variable (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}

/-- A fresh uniform draw misses every fixed affine span of at most
`dim E` points. No independence of those fixed points is needed. -/
theorem ae_outside_affineSpan (K : Set E) {s : Finset (Fin n)}
    (hs : s.card ≤ finrank ℝ E) (u : Fin n → E) :
    ∀ᵐ x ∂μ.restrict K, x ∉ affineSpan ℝ (u '' (s : Set (Fin n))) := by
  have hcard : (s : Set (Fin n)).encard ≤ finrank ℝ E := by simpa using hs
  have hne := affineSpan_image_ne_top_of_encard_le_finrank ℝ s.finite_toSet hcard u
  have hnull := Measure.addHaar_affineSubspace μ _ hne
  rw [ae_iff]
  simpa using (measure_mono_null (μ := μ.restrict K) (Subset.refl _)
    ((Measure.restrict_le_self (μ := μ) (s := K) _).trans_eq hnull |>.antisymm zero_le))

private theorem ae_affineIndepOn_insert [SigmaFinite (μ.restrict K)]
    (i : Fin (n+1)) (s : Finset (Fin (n+1))) (hi : i ∉ s) (hs : s.card ≤ finrank ℝ E)
    (ih : ∀ᵐ u ∂iid (μ.restrict K) (n+1), AffineIndepOn ℝ u s) :
    ∀ᵐ u ∂iid (μ.restrict K) (n+1), AffineIndepOn ℝ u (↑(insert i s : Finset _)) := by
  let v (b : Fin n → E) (x : E) : Fin (n+1) → E := i.insertNth x b
  have hmp := insert_preserving (μ.restrict K) i
  have hm := measurable_affineIndepOn (E := E) (insert i s)
  have old := Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae ih)
  rw [← hmp.map_eq, ae_map_iff hmp.aemeasurable hm]
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact hmp.measurable hm
  filter_upwards [old] with b hb
  filter_upwards [hb, ae_outside_affineSpan μ K hs (v b 0)] with x hx hnew
  rw [Finset.coe_insert]
  apply hx.insert
  have he : v b x '' (s : Set (Fin (n+1))) = v b 0 '' (s : Set (Fin (n+1))) := by
    apply Set.image_congr
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [v]
  change v b x i ∉ affineSpan ℝ (v b x '' (s : Set (Fin (n+1))))
  rw [he, show v b x i = x by simp [v]]
  exact hnew

theorem ae_affineIndepOn_iid (K : Set E) [SigmaFinite (μ.restrict K)]
    (s : Finset (Fin n)) (hs : s.card ≤ finrank ℝ E + 1) :
    ∀ᵐ u ∂iid (μ.restrict K) n, AffineIndepOn ℝ u s := by
  cases n with
  | zero =>
    have : s = ∅ := by ext i; exact Fin.elim0 i
    simp [this]
  | succ n =>
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi] at hs
      exact ae_affineIndepOn_insert μ i s hi (by omega) (ih (by omega))

theorem ae_indexed_general_position (K : Set E) [SigmaFinite (μ.restrict K)] (n : ℕ) :
    ∀ᵐ u ∂iid (μ.restrict K) n, ∀ s : Finset (Fin n), s.card ≤ finrank ℝ E + 1 →
      AffineIndependent ℝ (fun i : s => u i) :=
  ae_all_iff.mpr fun s => ae_all_iff.mpr fun hs => ae_affineIndepOn_iid μ K s hs

/-- Distinguishing labels and physical points is harmless almost surely. -/
theorem ae_iid_injective (K : Set E) [SigmaFinite (μ.restrict K)]
    (hd : 1 ≤ finrank ℝ E) (n : ℕ) :
    ∀ᵐ u ∂iid (μ.restrict K) n, Function.Injective u := by
  filter_upwards [ae_indexed_general_position μ K n] with u hu
  intro i j he
  by_contra hij
  have hcard : ({i,j} : Finset (Fin n)).card ≤ finrank ℝ E + 1 := by
    rw [Finset.card_pair hij]
    omega
  have ha : AffineIndepOn ℝ u (↑({i,j} : Finset (Fin n))) := hu _ hcard
  rw [Finset.coe_insert, Finset.coe_singleton, affineIndepOn_pair_iff ℝ hij] at ha
  exact ha he

/-- The set-based general-position hypothesis used by face incidence. -/
theorem ae_sampleGeneralPosition (K : Set E) [SigmaFinite (μ.restrict K)]
    (hd : 1 ≤ finrank ℝ E) (n : ℕ) :
    ∀ᵐ u ∂iid (μ.restrict K) n, SampleGeneralPosition (Finset.univ.image u) := by
  filter_upwards [ae_indexed_general_position μ K n, ae_iid_injective μ K hd n] with u hu hinj
  intro B hB hb
  obtain ⟨s, rfl⟩ := Finset.subset_univ_image_iff.mp hB
  rw [Finset.card_image_of_injective _ hinj] at hb
  have ha : AffineIndepOn ℝ u s := hu s hb.le
  change AffineIndepOn ℝ id ((s.image u) : Set E)
  rw [Finset.coe_image]
  exact ha.id_image

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem iid_cons_preserving (ν : Measure E) [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (fun z : E × (Fin n → E) => Fin.cons z.1 z.2)
      (ν.prod (iid ν n)) (iid ν (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => E) (fun _ => ν) 0).symm _
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq] using h

/-- On the product of a fresh draw and all old draws, the old labels
are injective, the new point is distinct, and the enlarged sample
satisfies the set-based general-position hypothesis. -/
theorem ae_addOne_position (K : Set E) [SigmaFinite (μ.restrict K)]
    (hd : 1 ≤ finrank ℝ E) (n : ℕ) :
    ∀ᵐ z ∂(μ.restrict K).prod (iid (μ.restrict K) n), Function.Injective z.2 ∧
      z.1 ∉ Finset.univ.image z.2 ∧
      SampleGeneralPosition (insert z.1 (Finset.univ.image z.2)) := by
  have hmp := iid_cons_preserving (μ.restrict K) n
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_iid_injective μ K hd (n+1)),
    hmp.quasiMeasurePreserving.ae (ae_sampleGeneralPosition μ K hd (n+1))] with z hi hg
  have he : Finset.univ.image (Fin.cons z.1 z.2 : Fin (n+1) → E) =
      insert z.1 (Finset.univ.image z.2) := by
    apply Finset.coe_injective
    simp [Fin.range_cons]
  refine ⟨?_, ?_, he ▸ hg⟩
  · intro i j hij
    exact Fin.succ_injective _ (hi (a₁ := i.succ) (a₂ := j.succ) (by simpa using hij))
  · intro hx
    obtain ⟨i, _, hi'⟩ := Finset.mem_image.mp hx
    exact Fin.succ_ne_zero i (hi (a₁ := i.succ) (a₂ := 0) (by simpa using hi'))

end KiwiLean.R191
end
