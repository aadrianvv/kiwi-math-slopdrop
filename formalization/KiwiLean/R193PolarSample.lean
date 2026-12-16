import KiwiLean.R193SuccessiveMinima
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete slicing: the polar sample-size lower bound

The lattice-counting average in R193 §2. At every translation, subtracting
one anchor maps all participating lattice points injectively into the
difference sample. Averaging over a fundamental region proves the bound
without asserting that an average-maximizing translation is attained.
-/

open MeasureTheory
open scoped ENNReal Pointwise BigOperators Classical

namespace KiwiLean.R193PolarSample

/-- A finite cover of the lattice differences of `A` bounds its Haar
measure by the size of the cover times the measure of a fundamental region.
The argument integrates the pointwise translate-count bound. -/
theorem measure_le_card_mul_fundamental_of_lattice_differences
    {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (L : AddSubgroup E) [Countable L] [MeasurableConstVAdd L E]
    {μ : Measure E} [VAddInvariantMeasure L E μ]
    {F A : Set E} (hFund : IsAddFundamentalDomain L F μ) (hA : MeasurableSet A)
    (B : Finset L)
    (hB : ∀ u ∈ A, ∀ v ∈ A, ∀ z : L, (z : E) = u - v → z ∈ B) :
    μ A ≤ (B.card : ℝ≥0∞) * μ F := by
  let I (z : L) (x : E) : ℝ≥0∞ := A.indicator (fun _ => 1) ((-z) +ᵥ x)
  have hI : ∀ z, Measurable (I z) := fun z =>
    (measurable_const.indicator hA).comp (measurable_const_vadd (-z))
  have hPoint (x : E) : (∑' z : L, I z x) ≤ (B.card : ℝ≥0∞) := by
    by_cases h : ∃ z : L, (-z) +ᵥ x ∈ A
    · obtain ⟨anchor, ha⟩ := h
      -- A translate hit by z has anchor - z in the difference cover.
      -- The inverse map turns that cover into a finite support for the count.
      let support := B.image (fun z : L => anchor - z)
      have hout (z : L) (hz : z ∉ support) : I z x = 0 := by
        have hn : (-z) +ᵥ x ∉ A := by
          intro hzin
          have hdiff : ((anchor - z : L) : E) = ((-z) +ᵥ x) - ((-anchor) +ᵥ x) := by
            simp only [AddSubgroup.coe_sub, AddSubgroup.vadd_def, AddSubgroup.coe_neg, vadd_eq_add]
            abel
          have hmem : anchor - z ∈ B := hB _ hzin _ ha _ hdiff
          exact hz (Finset.mem_image.mpr ⟨anchor - z, hmem, sub_sub_cancel _ _⟩)
        exact Set.indicator_of_notMem hn _
      calc
        (∑' z : L, I z x) = ∑ z ∈ support, I z x := tsum_eq_sum hout
        _ ≤ ∑ _ ∈ support, (1 : ℝ≥0∞) := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hzin : (-z) +ᵥ x ∈ A
          · simp only [I, Set.indicator_of_mem hzin, le_refl]
          · simp only [I, Set.indicator_of_notMem hzin, zero_le]
        _ = (support.card : ℝ≥0∞) := by simp
        _ ≤ (B.card : ℝ≥0∞) := by
          exact_mod_cast (Finset.card_image_le (s := B) (f := fun z : L => anchor - z))
    · have hzero : (fun z : L => I z x) = fun _ => 0 := by
        funext z
        exact Set.indicator_of_notMem (not_exists.mp h z) _
      rw [hzero, tsum_zero]
      exact bot_le
  calc
    μ A = ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator_const hA, one_mul]
    _ = ∑' z : L, ∫⁻ x in F, I z x ∂μ :=
      hFund.lintegral_eq_tsum' (A.indicator (fun _ => 1))
    _ = ∫⁻ x in F, ∑' z : L, I z x ∂μ :=
      (lintegral_tsum (fun z => (hI z).aemeasurable)).symm
    _ ≤ ∫⁻ _ in F, (B.card : ℝ≥0∞) ∂μ := lintegral_mono hPoint
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

open R193Dyadic (Grid Space)
open R193UpperCollision (realGrid closedPolar evaluation)

/-- The standard integral lattice as the basis lattice used by Mathlib's
fundamental-domain theorem. -/
private abbrev coordinateLattice (n : ℕ) : AddSubgroup (Space n) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup

private theorem mem_coordinateLattice_iff {n : ℕ} (x : Space n) :
    x ∈ coordinateLattice n ↔ ∃ z : Grid n, realGrid z = x := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ↔ _
  rw [(Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ]
  constructor
  · intro hx
    choose z hz using hx
    refine ⟨z, ?_⟩
    funext i
    simpa [realGrid] using hz i
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, by simp [realGrid]⟩

/-- The actual standard-lattice fundamental region has Lebesgue volume one.
This is the product of `[0,1)` in each real coordinate. -/
theorem volume_coordinate_fundamentalDomain (n : ℕ) :
    volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) = 1 := by
  rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
  simp

/-- A difference of two points in the half dilate belongs to the full
dilate. The witness is the midpoint with the second point negated. -/
theorem half_dilate_sub_mem_dilate {n : ℕ} {C : Set (Space n)}
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) (R : ℝ)
    {x y : Space n} (hx : x ∈ (R / 2) • C) (hy : y ∈ (R / 2) • C) :
    x - y ∈ R • C := by
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hy
  let w := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-v)
  have hw : w ∈ C := hC hu (hSym v hv) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  refine Set.mem_smul_set.mpr ⟨w, hw, ?_⟩
  funext i
  simp only [w, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- The actual standard-lattice counting average for a measurable half
dilate of a symmetric convex set. `S` can be any exhaustive finite cover of
the integer vectors in the full dilate. -/
theorem volume_half_dilate_le_sample_card {n : ℕ} (C : Set (Space n))
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) (R : ℝ)
    (hMeas : MeasurableSet ((R / 2) • C)) (S : Finset (Grid n))
    (hS : ∀ u, realGrid u ∈ R • C → u ∈ S) :
    volume ((R / 2) • C) ≤ (S.card : ℝ≥0∞) := by
  let toLattice (u : Grid n) : coordinateLattice n :=
    ⟨realGrid u, (mem_coordinateLattice_iff (realGrid u)).mpr ⟨u, rfl⟩⟩
  have hsurj : Function.Surjective toLattice := by
    intro z
    obtain ⟨u, hu⟩ := (mem_coordinateLattice_iff (z : Space n)).mp z.property
    exact ⟨u, Subtype.ext hu⟩
  let _ : Countable (coordinateLattice n) := hsurj.countable
  let B := S.image toLattice
  have hB (x) (hx : x ∈ (R / 2) • C) (y) (hy : y ∈ (R / 2) • C)
      (z : coordinateLattice n) (heq : (z : Space n) = x - y) : z ∈ B := by
    obtain ⟨u, hu⟩ := (mem_coordinateLattice_iff (z : Space n)).mp z.property
    have huC : realGrid u ∈ R • C := (hu.trans heq).symm ▸ half_dilate_sub_mem_dilate hC hSym R hx hy
    exact Finset.mem_image.mpr ⟨u, hS u huC, Subtype.ext hu⟩
  have hf := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume
  calc
    _ ≤ (B.card : ℝ≥0∞) * volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) :=
      measure_le_card_mul_fundamental_of_lattice_differences (coordinateLattice n) hf hMeas B hB
    _ ≤ (S.card : ℝ≥0∞) := by
      rw [volume_coordinate_fundamentalDomain, mul_one]
      exact_mod_cast (Finset.card_image_le (s := S) (f := toLattice))

/-- The pointwise polar is closed; conservatively no regularity of the
primal set is needed just for this property. -/
theorem isClosed_closedPolar {n : ℕ} (K : Set (Space n)) : IsClosed (closedPolar K) := by
  have hset : closedPolar K = ⋂ x ∈ K, {u : Space n | evaluation x u ≤ 1} := by
    ext u
    simp [closedPolar]
  rw [hset]
  exact isClosed_biInter fun x _ =>
    isClosed_le (LinearMap.continuous_of_finiteDimensional (evaluation x)) continuous_const

open R193Minima (convex_closedPolar symmetric_closedPolar exists_inner_coordinate_points
  polarLatticePoints mem_polarLatticePoints_iff card_polarLatticePoints_eq_ncard initialMinimaProduct
  SpansWithLatticePoints moderate_volume_actual_slice_of_total_product_and_sample)

/-- The sample is the entire indicated polar-dilate lattice set. Its
cardinality bounds the actual half-polar Lebesgue volume. -/
theorem half_polar_volume_le_sample_count {n : ℕ} (K : Set (Space n))
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    {R : ℝ} (hR : 0 < R) :
    volume ((R / 2) • closedPolar K) ≤
      (((R • closedPolar K) ∩ Set.range (@realGrid n)).ncard : ℝ≥0∞) := by
  obtain ⟨eps, heps, hInner⟩ := exists_inner_coordinate_points hOrigin
  let S := polarLatticePoints K (⊤ : Submodule ℝ (Space n)) R eps
  have hCard : S.card = ((R • closedPolar K) ∩ Set.range (@realGrid n)).ncard := by
    simpa [S] using card_polarLatticePoints_eq_ncard K hSym (⊤ : Submodule ℝ (Space n))
      hR heps hInner
  have hCover (u : Grid n) (hu : realGrid u ∈ R • closedPolar K) : u ∈ S :=
    (mem_polarLatticePoints_iff K hSym ⊤ hR heps hInner u).mpr ⟨Submodule.mem_top, hu⟩
  have hMeas : MeasurableSet ((R / 2) • closedPolar K) :=
    (IsClosed.smul₀ _ (isClosed_closedPolar K)).measurableSet
  rw [← hCard]
  exact volume_half_dilate_le_sample_card (closedPolar K) (convex_closedPolar K)
    (symmetric_closedPolar hSym) R hMeas S hCover

/-- Write out the exact volume scaling in the sample lower bound. This is
the first sample-size inequality in §2, independent of any volume-product
estimate. -/
theorem polar_volume_scaled_le_sample_count {n : ℕ} (K : Set (Space n))
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((R / 2)^n) * volume (closedPolar K) ≤
      (((R • closedPolar K) ∩ Set.range (@realGrid n)).ncard : ℝ≥0∞) := by
  have hScale : volume ((R / 2) • closedPolar K) =
      ENNReal.ofReal ((R / 2)^n) * volume (closedPolar K) := by
    simpa only [Module.finrank_fin_fun] using
      Measure.addHaar_smul_of_nonneg (volume : Measure (Space n))
        (by positivity : 0 ≤ R / 2) (closedPolar K)
  rw [← hScale]
  exact half_polar_volume_le_sample_count K hOrigin hSym hR

/-- For `R = D T`, the sole additional premise is the lower bound on
polar volume furnished by the source's volume-product argument. -/
theorem polar_sample_size_of_volume_lower {n : ℕ} (K : Set (Space n))
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    {D T : ℝ} (hD : 0 < D) (hT : 0 < T)
    (hPolar : ENNReal.ofReal ((2 / T)^n) ≤ volume (closedPolar K)) :
    D^n ≤ ((((D * T) • closedPolar K) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  have hR : 0 < D * T := mul_pos hD hT
  have hcancel : ((D * T) / 2)^n * (2 / T)^n = D^n := by
    rw [← mul_pow]
    congr 1
    field_simp [hT.ne']
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_natCast]
  calc
    ENNReal.ofReal (D^n) = ENNReal.ofReal (((D * T) / 2)^n) * ENNReal.ofReal ((2 / T)^n) := by
      rw [← ENNReal.ofReal_mul (by positivity), hcancel]
    _ ≤ ENNReal.ofReal (((D * T) / 2)^n) * volume (closedPolar K) :=
      mul_le_mul_right hPolar _
    _ ≤ _ := polar_volume_scaled_le_sample_count K hOrigin hSym hR

/-- The actual moderate-volume hard-case slice, now with the sample size
proved from the source lower bound on polar volume. The two remaining
quantitative inputs are the total-minima bound and that volume bound. -/
theorem moderate_volume_actual_slice_of_total_product_and_polar_volume {n : ℕ}
    (K : Set (Space n)) (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {T : ℝ} (hT : 0 < T) (hvol : T ≤ (16 : ℝ)^n)
    (j : ℕ) (hj : 2 * j < n)
    (hAll : initialMinimaProduct (closedPolar K) n ≤ T^n)
    (hHard : (1 / 2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j)
    (hPolar : ENNReal.ofReal ((2 / T)^n) ≤ volume (closedPolar K)) :
    ∃ W : Submodule ℝ (Space n), R193UpperCollision.LatticeSpanned W ∧
      Module.finrank ℝ W = j ∧ Module.finrank ℝ (R193UpperCollision.centralSection W) = n - j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((K ∩ (R193UpperCollision.centralSection W : Set (Space n)) ∩
          Set.range (@realGrid n)).ncard : ℝ) := by
  exact moderate_volume_actual_slice_of_total_product_and_sample K hK hOrigin hSym hSpan
    hT hvol j hj hAll hHard
    (polar_sample_size_of_volume_lower K hOrigin hSym (by positivity : 0 < (2 : ℝ)^16) hT hPolar)

end KiwiLean.R193PolarSample
