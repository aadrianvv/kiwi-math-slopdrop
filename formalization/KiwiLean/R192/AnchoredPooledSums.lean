import KiwiLean.R192.StableBandSummability

/-!
# R192 §2: the same ranked terms give the pooled and labeled sums

This is a deterministic identity of the actual padded Poisson marks.
Every unobserved position contributes zero. Flatten the band/position
array only after proving absolute convergence from its scalar jump
size sum. Undoing the second color's scale shifts its band indices but
does not change the identity with the original pooled terms.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Matrix Classical

namespace KiwiLean.R192.AnchoredPooledSums

open PositiveStableLaw StableGeometricBands StableBandCoupling PooledBandMatrixLaw
  FiniteMarkedPoisson FiniteMarkedThinning PaddedMarkedThinning MarkedIntensityTransport
  StableBandSummability StableBandMatrixReadout StableMatrixLaplace

noncomputable section

variable {E : Type*}

private theorem splitTuple_left_sum (g : E → ℝ) {n : ℕ}
    (s : Set (Fin n)) (x : Fin n → E) :
    observedSum g (splitTuple s x).1 = ∑ i : Fin n, if i ∈ s then g (x i) else 0 := by
  classical
  let e := Fintype.equivFin s
  change (∑ j : Fin (Fintype.card s), g (x (e.symm j).val)) = _
  calc
    _ = ∑ i : s, g (x i.val) := e.symm.sum_comp (fun i : s => g (x i.val))
    _ = _ := (Finset.sum_congr_set s (fun i => if i ∈ s then g (x i) else 0)
      (fun i => g (x i.val)) (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)).symm

private theorem splitTuple_right_sum (g : E → ℝ) {n : ℕ}
    (s : Set (Fin n)) (x : Fin n → E) :
    observedSum g (splitTuple s x).2 = ∑ i : Fin n, if i ∈ s then 0 else g (x i) := by
  classical
  let e := Fintype.equivFin ↥sᶜ
  change (∑ j : Fin (Fintype.card ↥sᶜ), g (x (e.symm j).val)) = _
  calc
    _ = ∑ i : ↥sᶜ, g (x i.val) := e.symm.sum_comp (fun i : ↥sᶜ => g (x i.val))
    _ = _ := by
      simpa only [Set.mem_compl_iff, ite_not] using
        (Finset.sum_congr_set sᶜ (fun i => if i ∈ sᶜ then g (x i) else 0)
          (fun i => g (x i.val)) (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)).symm

/-- An unobserved padded position contributes no physical jump. -/
def countedWeight (g : E → ℝ) (x : ℕ × (ℕ → E)) (i : ℕ) : ℝ :=
  if i < x.1 then g (x.2 i) else 0

theorem tsum_countedWeight (g : E → ℝ) (x : ℕ × (ℕ → E)) :
    (∑' i, countedWeight g x i) = markedSum g x := by
  rw [tsum_eq_sum (s := Finset.range x.1) (fun i h => by
      have h' : ¬i < x.1 := by simpa using h
      simp [countedWeight, h']),
    markedSum]
  exact Finset.sum_congr rfl fun i hi => by simp [countedWeight, Finset.mem_range.mp hi]

/-- Types of the raw common-band experiments. -/
abbrev PooledState (E : Type*) := (ℤ → ℕ × (ℕ → E)) × (ℤ → Set ℕ)

def rawFlat (g : E → ℝ) (z : PooledState E) (u : ℤ × ℕ) : ℝ :=
  countedWeight g (z.1 u.1) u.2

def firstFlat (g : E → ℝ) (z : PooledState E) (u : ℤ × ℕ) : ℝ :=
  if u.2 ∈ z.2 u.1 then rawFlat g z u else 0

def secondFlat (g : E → ℝ) (z : PooledState E) (u : ℤ × ℕ) : ℝ :=
  if u.2 ∈ z.2 u.1 then 0 else rawFlat g z u

theorem first_add_secondFlat (g : E → ℝ) (z : PooledState E) (u : ℤ × ℕ) :
    firstFlat g z u + secondFlat g z u = rawFlat g z u := by
  by_cases h : u.2 ∈ z.2 u.1 <;> simp [firstFlat, secondFlat, h]

theorem summable_rawFlat_nonneg {g : E → ℝ} (gn : ∀ a, 0 ≤ g a) {z : PooledState E}
    (size : Summable (fun k => markedSum g (z.1 k))) :
    Summable (rawFlat g z) := by
  apply (summable_prod_of_nonneg (fun u => ?_)).mpr
  · exact ⟨fun k => summable_of_ne_finset_zero (s := Finset.range (z.1 k).1)
        (fun i h => by
          have h' : ¬i < (z.1 k).1 := by simpa using h
          simp [rawFlat, countedWeight, h']),
      by simpa only [rawFlat, tsum_countedWeight] using size⟩
  · unfold rawFlat countedWeight
    split_ifs <;> first | exact le_rfl | exact gn _

theorem firstFlat_tsum (g : E → ℝ) (z : PooledState E) (converges : Summable (firstFlat g z)) :
    (∑' u, firstFlat g z u) = ∑' k, observedSum g (splitPadded (z.1 k, z.2 k)).1 := by
  rw [converges.tsum_prod]
  apply tsum_congr
  intro k
  rw [tsum_eq_sum (s := Finset.range (z.1 k).1) (fun i h => by
      have h' : ¬i < (z.1 k).1 := by simpa using h
      simp [firstFlat, rawFlat, countedWeight, h'])]
  change _ = observedSum g (splitTuple (prefixColors (z.1 k).1 (z.2 k))
    (prefixMarks (z.1 k).1 (z.1 k).2)).1
  rw [splitTuple_left_sum]
  change _ = ∑ i : Fin (z.1 k).1, if (i : ℕ) ∈ z.2 k then g ((z.1 k).2 i) else 0
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ z.2 k then g ((z.1 k).2 i) else 0)]
  exact Finset.sum_congr rfl fun i hi => by
    simp [firstFlat, rawFlat, countedWeight, Finset.mem_range.mp hi]

theorem secondFlat_tsum (g : E → ℝ) (z : PooledState E) (converges : Summable (secondFlat g z)) :
    (∑' u, secondFlat g z u) = ∑' k, observedSum g (splitPadded (z.1 k, z.2 k)).2 := by
  rw [converges.tsum_prod]
  apply tsum_congr
  intro k
  rw [tsum_eq_sum (s := Finset.range (z.1 k).1) (fun i h => by
      have h' : ¬i < (z.1 k).1 := by simpa using h
      simp [secondFlat, rawFlat, countedWeight, h'])]
  change _ = observedSum g (splitTuple (prefixColors (z.1 k).1 (z.2 k))
    (prefixMarks (z.1 k).1 (z.1 k).2)).2
  rw [splitTuple_right_sum]
  change _ = ∑ i : Fin (z.1 k).1, if (i : ℕ) ∈ z.2 k then 0 else g ((z.1 k).2 i)
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ z.2 k then 0 else g ((z.1 k).2 i))]
  exact Finset.sum_congr rfl fun i hi => by
    simp [secondFlat, rawFlat, countedWeight, Finset.mem_range.mp hi]

variable {A : Type*} [MeasurableSpace A]

/-- The actual marked intensity's inverse scale has a linear
effect on the nonnegative jump-size observable, everywhere. -/
theorem mark_dilation_symm {r : ℝ} (hr : 0 < r) (z : ℝ × A) :
    mark ((markedDilation A hr).symm z).1 = r⁻¹ * mark z.1 := by
  change max 0 (r⁻¹ * z.1) = r⁻¹ * max 0 z.1
  rw [mul_max_of_nonneg 0 z.1 (inv_nonneg.mpr hr.le), mul_zero]

private theorem observedSum_unscale {r : ℝ} (hr : 0 < r) {g : ℝ × A → ℝ}
    (hg : ∀ x, g ((markedDilation A hr).symm x) = r⁻¹ * g x) (x : Sample (ℝ × A)) :
    observedSum g (sampleMap (markedDilation A hr).symm x) = r⁻¹ * observedSum g x := by
  change (∑ i : Fin x.1, g ((markedDilation A hr).symm (x.2 i))) = _
  simp only [hg, observedSum, Finset.mul_sum]

/-- Deterministic identification of the first color and the rescaled
second color, expressed at any linear-in-jump-size scalar entry. -/
theorem pooled_observed_decomposition {r : ℝ} (hr : 0 < r) {g : ℝ × A → ℝ}
    (hg : ∀ x, g ((markedDilation A hr).symm x) = r⁻¹ * g x)
    (z : PooledState (ℝ × A))
    (firstSum : Summable (firstFlat g z)) (secondSum : Summable (secondFlat g z)) :
    (∑' k, observedSum g ((splitAndUndo hr z).1 k)) = ∑' u, firstFlat g z u ∧
      (∑' k, markedSum g (z.1 k)) =
        (∑' k, observedSum g ((splitAndUndo hr z).1 k)) +
          r * (∑' k, observedSum g ((splitAndUndo hr z).2 k)) := by
  have first : (∑' k, observedSum g ((splitAndUndo hr z).1 k)) = ∑' u, firstFlat g z u :=
    (firstFlat_tsum g z firstSum).symm
  refine ⟨first, ?_⟩
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => k + bandShift r
      invFun := fun k => k - bandShift r
      left_inv := by intro k; change k + bandShift r - bandShift r = k; omega
      right_inv := by intro k; change k - bandShift r + bandShift r = k; omega }
  have sec (k : ℤ) :
      observedSum g ((splitAndUndo hr z).2 k) =
        r⁻¹ * observedSum g (splitPadded (z.1 (e k), z.2 (e k))).2 :=
    observedSum_unscale hr hg _
  have second : r * (∑' k, observedSum g ((splitAndUndo hr z).2 k)) = ∑' u, secondFlat g z u := by
    calc
      _ = r * (∑' k, r⁻¹ * observedSum g (splitPadded (z.1 (e k), z.2 (e k))).2) :=
        congrArg (fun t => r * t) (tsum_congr sec)
      _ = _ := by
        rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        rw [e.tsum_eq (fun k => observedSum g (splitPadded (z.1 k, z.2 k)).2)]
        exact (secondFlat_tsum g z secondSum).symm
  have both : (fun u => firstFlat g z u + secondFlat g z u) = rawFlat g z :=
    funext (first_add_secondFlat g z)
  have raw : Summable (rawFlat g z) := both ▸ firstSum.add secondSum
  rw [first, second, ← firstSum.tsum_add secondSum, both, raw.tsum_prod]
  simp only [rawFlat, tsum_countedWeight]

theorem paddedTotals (g : E → ℝ) (sample : ℕ × (ℕ → E)) (labels : Set ℕ) :
    markedSum g sample =
      observedSum g (splitPadded (sample, labels)).1 +
      observedSum g (splitPadded (sample, labels)).2 := by
  change markedSum g sample =
    observedSum g (splitTuple (prefixColors sample.1 labels) (prefixMarks sample.1 sample.2)).1 +
    observedSum g (splitTuple (prefixColors sample.1 labels) (prefixMarks sample.1 sample.2)).2
  rw [splitTuple_left_sum, splitTuple_right_sum, ← Finset.sum_add_distrib, markedSum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ prefixColors sample.1 labels <;> simp [h, prefixMarks]

/-- Summability of nonnegative size from the two original-size
component arrays implies it for the uncolored pooled array itself. -/
theorem pooled_size_from_components {r : ℝ} (hr : 0 < r) (z : PooledState (ℝ × A))
    (firstSum : Summable (fun k => observedSum (fun x => mark x.1) ((splitAndUndo hr z).1 k)))
    (secondSum : Summable (fun k => observedSum (fun x => mark x.1) ((splitAndUndo hr z).2 k))) :
    Summable (fun k => markedSum (fun x => mark x.1) (z.1 k)) := by
  let g (x : ℝ × A) := mark x.1
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => k + bandShift r
      invFun := fun k => k - bandShift r
      left_inv := by intro k; change k + bandShift r - bandShift r = k; omega
      right_inv := by intro k; change k - bandShift r + bandShift r = k; omega }
  have eq (k : ℤ) : observedSum g (splitPadded (z.1 (e k), z.2 (e k))).2 =
      r * observedSum g ((splitAndUndo hr z).2 k) := by
    change _ = r * observedSum g (sampleMap (markedDilation A hr).symm
      (splitPadded (z.1 (e k), z.2 (e k))).2)
    rw [observedSum_unscale hr (g := g) (mark_dilation_symm hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have second : Summable (fun k => observedSum g (splitPadded (z.1 k, z.2 k)).2) :=
    e.summable_iff.mp (by
      change Summable (fun k => observedSum g (splitPadded (z.1 (e k), z.2 (e k))).2)
      simpa only [eq] using secondSum.mul_left r)
  have both := firstSum.add second
  exact both.congr (fun k => (paddedTotals g (z.1 k) (z.2 k)).symm)

end

end KiwiLean.R192.AnchoredPooledSums
