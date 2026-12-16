module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R189: Fourier series on the finite coordinate torus

The Poisson step uses the actual product torus (ℝ/ℤ)^ι, not repeated
isotropic one-dimensional theta identities. Integer translates tile
the half-open coordinate cube. Its integral unfolds over all of ℝ^ι,
and a Fourier monomial is invariant under every such translate.
-/

namespace KiwiLean.R189.CoordinatePoisson

open Function MeasureTheory Set TopologicalSpace UnitAddTorus
open scoped ENNReal

noncomputable section

variable {ι : Type*}

/-- Cast integer coordinates into real coordinates. -/
def integerCast : (ι → ℤ) →+ (ι → ℝ) where
  toFun n i := n i
  map_zero' := by ext i; simp
  map_add' m n := by ext i; simp

theorem integerCast_injective : Injective (integerCast (ι := ι)) := fun _ _ h =>
  funext fun i => Int.cast_injective (congrFun h i)

/-- The half-open unit cube, using the same endpoints as the torus integral. -/
def unitCell : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

/-- The quotient map from real coordinates to the product unit torus. -/
def quotientCoordinates (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

theorem isOpenQuotientMap_quotientCoordinates :
    IsOpenQuotientMap (quotientCoordinates (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem quotientCoordinates_add_integer (x : ι → ℝ) (n : ι → ℤ) :
    quotientCoordinates (x + integerCast n) = quotientCoordinates x := by
  funext i
  change ((x i + (n i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  have zero : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.intCast_mem_zmultiples_one (n i))
  rw [QuotientAddGroup.mk_add, zero, add_zero]

theorem exists_integer_of_quotientCoordinates_eq {x y : ι → ℝ}
    (equal : quotientCoordinates x = quotientCoordinates y) :
    ∃ n : ι → ℤ, y = x + integerCast n := by
  have each (i : ι) : ∃ n : ℤ, y i - x i = n := by
    have same : (y i : UnitAddCircle) = (x i : UnitAddCircle) := (congrFun equal i).symm
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n • (1 : ℝ) = y i - x i :=
      AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp same)
    exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  choose n hn using each
  refine ⟨n, funext fun i => ?_⟩
  change y i = x i + (n i : ℝ)
  linarith [hn i]

/-- Sum over every real integer-grid translate, in the chosen coordinates. -/
def periodization (f : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑' n : ι → ℤ, f (x + integerCast n)

theorem periodization_add_integer (f : (ι → ℝ) → ℂ) (x : ι → ℝ) (m : ι → ℤ) :
    periodization f (x + integerCast m) = periodization f x := by
  unfold periodization
  calc
    _ = ∑' n : ι → ℤ, f (x + integerCast (m + n)) := by
      refine tsum_congr fun n => ?_
      rw [map_add, add_assoc]
    _ = _ := (Equiv.addLeft m).tsum_eq (fun n : ι → ℤ => f (x + integerCast n))

variable [Fintype ι]

/-- This is a genuine fundamental domain for the real integer grid.
Existence and uniqueness of the coordinate shifts are checked separately
at each coordinate. -/
theorem isAddFundamentalDomain_unitCell :
    IsAddFundamentalDomain (integerCast (ι := ι)).range (unitCell (ι := ι))
      (volume : Measure (ι → ℝ)) := by
  let e := Equiv.ofInjective integerCast (integerCast_injective (ι := ι))
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)).nullMeasurableSet fun x => ?_
  refine e.bijective.existsUnique_iff.2 ?_
  have oneCoord (i : ι) : ∃! n : ℤ, (n : ℝ) + x i ∈ Ioc (0 : ℝ) 1 := by
    simpa only [zero_add, zsmul_eq_mul, mul_one, add_comm (x i)]
      using existsUnique_add_zsmul_mem_Ioc (one_pos : (0 : ℝ) < 1) (x i) 0
  choose n hn using oneCoord
  refine ⟨n, ?_, ?_⟩
  · intro i
    exact (hn i).1
  · intro m found
    exact funext fun i => (hn i).2 (m i) (found i)

/-- Unfolding on the actual finite coordinate cube. The extended norm
budget for moving the integral through the sum is just `∫ ‖f‖`
over the whole cover; this is checked using the same fundamental domain. -/
theorem integral_periodization_unitCell {f : (ι → ℝ) → ℂ} (integrable : Integrable f) :
    (∫ x in (unitCell : Set (ι → ℝ)), periodization f x) = ∫ x, f x := by
  let grid := (integerCast (ι := ι)).range
  let e := Equiv.ofInjective integerCast (integerCast_injective (ι := ι))
  let : Countable grid := e.symm.injective.countable
  let μ : Measure (ι → ℝ) := volume.restrict unitCell
  have domain : IsAddFundamentalDomain grid unitCell volume := isAddFundamentalDomain_unitCell
  have termsMeasurable (n : ι → ℤ) :
      AEStronglyMeasurable (fun x => f (x + integerCast n)) μ :=
    ((measurePreserving_add_right volume (integerCast n)).integrable_comp_of_integrable
      integrable).restrict.aestronglyMeasurable
  have sumNormReindex :
      (∑' n : ι → ℤ, ∫⁻ x in unitCell, ‖f (x + integerCast n)‖ₑ) =
        ∑' z : grid, ∫⁻ x in unitCell, ‖f (z +ᵥ x)‖ₑ := by
    exact (tsum_congr fun n => by
      change (∫⁻ x in unitCell, ‖f (x + integerCast n)‖ₑ) =
        ∫⁻ x in unitCell, ‖f (integerCast n + x)‖ₑ
      simp only [add_comm (integerCast n)]).trans
      (e.tsum_eq (fun z : grid => ∫⁻ x in unitCell, ‖f (z +ᵥ x)‖ₑ))
  have finiteBudget : (∑' n : ι → ℤ, ∫⁻ x, ‖f (x + integerCast n)‖ₑ ∂μ) ≠ ∞ := by
    change (∑' n : ι → ℤ, ∫⁻ x in unitCell, ‖f (x + integerCast n)‖ₑ) ≠ ∞
    rw [sumNormReindex, ← domain.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
    exact ne_of_lt integrable.2
  change (∫ x, ∑' n : ι → ℤ, f (x + integerCast n) ∂μ) = ∫ x, f x
  rw [integral_tsum termsMeasurable finiteBudget]
  have sumReindex :
      (∑' n : ι → ℤ, ∫ x in unitCell, f (x + integerCast n)) =
        ∑' z : grid, ∫ x in unitCell, f (z +ᵥ x) := by
    exact (tsum_congr fun n => by
      change (∫ x in unitCell, f (x + integerCast n)) =
        ∫ x in unitCell, f (integerCast n + x)
      simp only [add_comm (integerCast n)]).trans
      (e.tsum_eq (fun z : grid => ∫ x in unitCell, f (z +ᵥ x)))
  exact sumReindex.trans (domain.integral_eq_tsum'' f integrable).symm

/-- Each translated copy is a continuous function on the real cover. -/
def translated (f : C(ι → ℝ, ℂ)) (n : ι → ℤ) : C(ι → ℝ, ℂ) :=
  f.comp (ContinuousMap.addRight (integerCast n))

/-- Local normal convergence gives a continuous lift on the torus. -/
theorem exists_continuous_periodization (f : C(ι → ℝ, ℂ))
    (localSummable : ∀ K : Compacts (ι → ℝ),
      Summable fun n : ι → ℤ => ‖(translated f n).restrict K‖) :
    ∃ g : C(UnitAddTorus ι, ℂ), ∀ x, g (quotientCoordinates x) = periodization f x := by
  let continuousSum : C(ι → ℝ, ℂ) := ∑' n : ι → ℤ, translated f n
  have continuousSum_eq (x : ι → ℝ) : continuousSum x = periodization f x := by
    change (∑' n : ι → ℤ, translated f n) x = _
    rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm localSummable)]
    rfl
  have quotientMap := isOpenQuotientMap_quotientCoordinates (ι := ι)
  let reps (y : UnitAddTorus ι) := (quotientMap.surjective y).choose
  let descended (y : UnitAddTorus ι) := periodization f (reps y)
  have evaluates (x : ι → ℝ) : descended (quotientCoordinates x) = periodization f x := by
    have same : quotientCoordinates x = quotientCoordinates (reps (quotientCoordinates x)) :=
      (quotientMap.surjective (quotientCoordinates x)).choose_spec.symm
    obtain ⟨n, representation⟩ := exists_integer_of_quotientCoordinates_eq same
    change periodization f (reps (quotientCoordinates x)) = _
    rw [representation, periodization_add_integer]
  have continuousDescended : Continuous descended := by
    apply quotientMap.continuous_comp_iff.mp
    have comp_eq : descended ∘ quotientCoordinates = ⇑continuousSum :=
      funext fun x => (evaluates x).trans (continuousSum_eq x).symm
    rw [comp_eq]
    exact continuousSum.continuous
  exact ⟨⟨descended, continuousDescended⟩, evaluates⟩

/-- The actual mFourier monomial pulled back to real coordinates. -/
def phase (n : ι → ℤ) (x : ι → ℝ) : ℂ := mFourier n (quotientCoordinates x)

theorem norm_phase (n : ι → ℤ) (x : ι → ℝ) : ‖phase n x‖ = 1 := by
  simp only [phase, mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

theorem continuous_phase (n : ι → ℤ) : Continuous (phase n) :=
  (mFourier n).continuous.comp isOpenQuotientMap_quotientCoordinates.continuous

/-- The Fourier coefficient of the continuous periodization equals the
whole-space integral against the pulled-back negative-frequency monomial. -/
theorem mFourierCoeff_periodization {f : (ι → ℝ) → ℂ} (integrable : Integrable f)
    (g : C(UnitAddTorus ι, ℂ)) (lift : ∀ x, g (quotientCoordinates x) = periodization f x)
    (n : ι → ℤ) :
    mFourierCoeff (g : UnitAddTorus ι → ℂ) n = ∫ x, phase (-n) x * f x := by
  rw [mFourierCoeff_eq_integral (g : UnitAddTorus ι → ℂ) n (0 : ι → ℝ)]
  simp only [Pi.zero_apply, zero_add]
  change (∫ x in unitCell, phase (-n) x • g (quotientCoordinates x)) = ∫ x, phase (-n) x * f x
  have periodizeProduct (x : ι → ℝ) :
      phase (-n) x * periodization f x = periodization (fun y => phase (-n) y * f y) x := by
    rw [periodization, periodization, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [phase, quotientCoordinates_add_integer]
  have phaseIntegrable : Integrable (fun x => phase (-n) x * f x) := by
    refine integrable.norm.mono'
      ((continuous_phase (-n)).aestronglyMeasurable.mul integrable.1) ?_
    exact ae_of_all _ fun x => by rw [norm_mul, norm_phase, one_mul]
  simp_rw [lift, smul_eq_mul, periodizeProduct]
  exact integral_periodization_unitCell phaseIntegrable

/-- Finite-dimensional Poisson summation on the coordinate grid,
with locally normally convergent periodization and summable coefficients.
Evaluation is pointwise at every real translate. -/
theorem coordinate_poisson (f : C(ι → ℝ, ℂ)) (integrable : Integrable f)
    (localSummable : ∀ K : Compacts (ι → ℝ),
      Summable fun n : ι → ℤ => ‖(translated f n).restrict K‖)
    (coefficientsSummable : Summable fun n : ι → ℤ => ∫ x, phase (-n) x * f x)
    (x : ι → ℝ) :
    periodization f x = ∑' n : ι → ℤ, (∫ y, phase (-n) y * f y) * phase n x := by
  obtain ⟨g, lift⟩ := exists_continuous_periodization f localSummable
  have coefficients (n : ι → ℤ) := mFourierCoeff_periodization integrable g lift n
  have summed : Summable (mFourierCoeff (g : UnitAddTorus ι → ℂ)) :=
    coefficientsSummable.congr fun n => (coefficients n).symm
  have reached := hasSum_mFourier_series_apply_of_summable summed (quotientCoordinates x)
  rw [← lift x]
  simpa only [smul_eq_mul, coefficients, phase] using reached.tsum_eq.symm

end
end KiwiLean.R189.CoordinatePoisson
