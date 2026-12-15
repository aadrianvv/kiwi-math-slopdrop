module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Finite.Lemmas
public import KiwiLean.R189.WindingRationalWindows

@[expose] public section

/-!
# R189: the actual least rational-approximation scale

The components of X bound both integer coordinates on each sublevel.
A finite search below the value at (1,0) therefore attains the
infimum. A common factor g>1 would scale down X by g, contradicting
minimality. The upper estimate uses the pinned Dirichlet theorem
with n=floor √(B/s), giving the same √(2B/s) as the source's
two-dimensional Minkowski proof.

Outside the central interval, (B/s)|τ|>1. Split into q=0, |q|=1,
and |q|≥2; for |q|=1 the nearest integer to τq can be chosen as
zero. This gives the lower √2 for every nonzero pair.
-/

namespace KiwiLean.R189.WindingMinimumScale

open Set MeasureTheory
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingRationalWindows

noncomputable section

local notation "leftEnd" => (-(1 / 2) : ℝ)
local notation "rightEnd" => (1 / 2 : ℝ)

/-- The literal index set of all nonzero integer pairs, not just coprime pairs. -/
abbrev NonzeroPair := {z : ℤ × ℤ // z.1 ≠ 0 ∨ z.2 ≠ 0}

/-- The source's minimum, initially defined as an infimum. -/
def minimumX (B s τ : ℝ) : ℝ :=
  sInf (Set.range fun z : NonzeroPair => windingScale B s τ z.1.1 z.1.2)

/-- Bound q by Y and p by Ys/B+|τ|Y, so each sublevel is finite. -/
theorem windingScale_finite_sublevel {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (τ : ℝ) {Y : ℝ} (YNonneg : 0 ≤ Y) :
    {z : ℤ × ℤ | windingScale B s τ z.1 z.2 ≤ Y}.Finite := by
  let qBound := ⌊Y⌋
  let pBound := ⌊Y * s / B + |τ| * Y⌋
  let box := (Finset.Icc (-qBound) qBound).product (Finset.Icc (-pBound) pBound)
  refine box.finite_toSet.subset ?_
  rintro ⟨q, p⟩ h
  obtain ⟨qAbs, displacement⟩ := windingScale_components_le BPositive sPositive YNonneg h
  have pAbs : |(p : ℝ)| ≤ Y * s / B + |τ| * Y := by
    calc
      _ ≤ |(p : ℝ) - τ * (q : ℝ)| + |τ * (q : ℝ)| :=
        by simpa only [sub_add_cancel] using abs_add_le ((p : ℝ) - τ * (q : ℝ)) (τ * (q : ℝ))
      _ = |(p : ℝ) - τ * (q : ℝ)| + |τ| * |(q : ℝ)| := by rw [abs_mul]
      _ ≤ _ := add_le_add displacement (mul_le_mul_of_nonneg_left qAbs (abs_nonneg τ))
  have qInt : |q| ≤ qBound := Int.le_floor.mpr (by exact_mod_cast qAbs)
  have pInt : |p| ≤ pBound := Int.le_floor.mpr (by exact_mod_cast pAbs)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp qInt), Finset.mem_Icc.mpr (abs_le.mp pInt)⟩

/-- A nonzero pair attains the global least value. -/
theorem exists_windingScale_minimizer {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (τ : ℝ) :
    ∃ q p : ℤ, (q ≠ 0 ∨ p ≠ 0) ∧
      ∀ q' p' : ℤ, (q' ≠ 0 ∨ p' ≠ 0) → windingScale B s τ q p ≤ windingScale B s τ q' p' := by
  let cap := windingScale B s τ 1 0
  let candidates : Set (ℤ × ℤ) :=
    {z | windingScale B s τ z.1 z.2 ≤ cap ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}
  have finite : candidates.Finite :=
    (windingScale_finite_sublevel BPositive sPositive τ (Real.sqrt_nonneg _)).subset fun _ h => h.1
  have some : candidates.Nonempty := ⟨(1, 0), le_rfl, Or.inl one_ne_zero⟩
  obtain ⟨⟨q, p⟩, chosen, least⟩ :=
    Set.exists_min_image candidates (fun z : ℤ × ℤ => windingScale B s τ z.1 z.2) finite some
  refine ⟨q, p, chosen.2, fun q' p' hNonzero => ?_⟩
  by_cases underCap : windingScale B s τ q' p' ≤ cap
  · exact least (q', p') ⟨underCap, hNonzero⟩
  · exact chosen.1.trans (lt_of_not_ge underCap).le

/-- A nonzero pair has strictly positive X, whether or not it is coprime. -/
theorem windingScale_pos_of_nonzero {B s τ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    {q p : ℤ} (nonzero : q ≠ 0 ∨ p ≠ 0) : 0 < windingScale B s τ q p := by
  by_contra! nonpositive
  obtain ⟨qAbs, displacement⟩ :=
    windingScale_components_le BPositive sPositive (Y := 0) le_rfl nonpositive
  have qZeroReal : (q : ℝ) = 0 := abs_eq_zero.mp (le_antisymm qAbs (abs_nonneg _))
  have qZero : q = 0 := by exact_mod_cast qZeroReal
  have pAbs : |(p : ℝ)| ≤ 0 := by
    simpa only [qZero, Int.cast_zero, mul_zero, sub_zero, zero_mul, zero_div] using displacement
  have pZeroReal : (p : ℝ) = 0 := abs_eq_zero.mp (le_antisymm pAbs (abs_nonneg _))
  have pZero : p = 0 := by exact_mod_cast pZeroReal
  exact nonzero.elim (fun h => h qZero) (fun h => h pZero)

/-- Scaling both integer coordinates by a nonnegative integer scales X
by the same factor. -/
theorem windingScale_mul_int (B s τ : ℝ) (k q p : ℤ) (kNonneg : 0 ≤ k) :
    windingScale B s τ (k * q) (k * p) = (k : ℝ) * windingScale B s τ q p := by
  have realNonneg : 0 ≤ (k : ℝ) := by exact_mod_cast kNonneg
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg realNonneg (Real.sqrt_nonneg _))).mp
  change windingScale B s τ (k * q) (k * p) ^ 2 = ((k : ℝ) * windingScale B s τ q p) ^ 2
  rw [windingScale_sq, mul_pow, windingScale_sq]
  push_cast
  ring

/-- Every minimizer is primitive: divide out a common factor g>1 and
use the strict positivity of the scale of the quotient pair. -/
theorem windingScale_minimizer_isCoprime {B s τ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    {q p : ℤ} (nonzero : q ≠ 0 ∨ p ≠ 0)
    (least : ∀ q' p' : ℤ, (q' ≠ 0 ∨ p' ≠ 0) → windingScale B s τ q p ≤ windingScale B s τ q' p') :
    IsCoprime q p := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  let g := Int.gcd q p
  change g = 1
  by_contra notOne
  have gPositive : 0 < g := by
    dsimp only [g]
    rcases nonzero with hq | hp
    · exact Int.gcd_pos_of_ne_zero_left p hq
    · rw [Int.gcd_comm q p]
      exact Int.gcd_pos_of_ne_zero_left q hp
  have gGreater : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  obtain ⟨q', qEq⟩ := Int.gcd_dvd_left q p
  obtain ⟨p', pEq⟩ := Int.gcd_dvd_right q p
  change q = (g : ℤ) * q' at qEq
  change p = (g : ℤ) * p' at pEq
  have quotientNonzero : q' ≠ 0 ∨ p' ≠ 0 := by
    by_contra! zero
    have qZero : q = 0 := by rw [qEq, zero.1, mul_zero]
    have pZero : p = 0 := by rw [pEq, zero.2, mul_zero]
    exact nonzero.elim (fun h => h qZero) (fun h => h pZero)
  have quotientScalePositive := windingScale_pos_of_nonzero BPositive sPositive (τ := τ) quotientNonzero
  have strict : windingScale B s τ q' p' < windingScale B s τ q p := by
    calc
      _ < (g : ℝ) * windingScale B s τ q' p' := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right gGreater quotientScalePositive
      _ = windingScale B s τ ((g : ℤ) * q') ((g : ℤ) * p') := by
        simpa only [Int.cast_natCast] using
          (windingScale_mul_int B s τ (g : ℤ) q' p' (Int.natCast_nonneg g)).symm
      _ = _ := by rw [← qEq, ← pEq]
  exact (not_lt_of_ge (least q' p' quotientNonzero)) strict

/-- The infimum is attained by a coprime pair. -/
theorem minimumX_attained_primitive {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (τ : ℝ) :
    ∃ q p : ℤ, IsCoprime q p ∧ windingScale B s τ q p = minimumX B s τ := by
  obtain ⟨q, p, nonzero, least⟩ := exists_windingScale_minimizer BPositive sPositive τ
  have actualLeast : IsLeast (Set.range fun z : NonzeroPair => windingScale B s τ z.1.1 z.1.2)
      (windingScale B s τ q p) := by
    refine ⟨⟨⟨(q, p), nonzero⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact least z.1.1 z.1.2 z.2
  exact ⟨q, p, windingScale_minimizer_isCoprime BPositive sPositive nonzero least,
    actualLeast.csInf_eq.symm⟩

theorem minimumX_le_windingScale (B s τ : ℝ) {q p : ℤ} (nonzero : q ≠ 0 ∨ p ≠ 0) :
    minimumX B s τ ≤ windingScale B s τ q p := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨⟨(q, p), nonzero⟩, rfl⟩

/-- Exact equivalence of a minimum sublevel and the pair witness used
in the rational-window measure proof. -/
theorem minimumX_le_iff_exists_pair {B s τ Y : ℝ}
    (BPositive : 0 < B) (sPositive : 0 < s) :
    minimumX B s τ ≤ Y ↔ ∃ q p : ℤ, (q ≠ 0 ∨ p ≠ 0) ∧ windingScale B s τ q p ≤ Y := by
  constructor
  · intro under
    obtain ⟨q, p, primitive, eq⟩ := minimumX_attained_primitive BPositive sPositive τ
    exact ⟨q, p, primitive.ne_zero_or_ne_zero, eq.trans_le under⟩
  · rintro ⟨q, p, nonzero, under⟩
    exact (minimumX_le_windingScale B s τ nonzero).trans under

theorem minimumX_window_eq_smallXWindow {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (Y : ℝ) :
    {τ | τ ∈ Icc leftEnd rightEnd ∧ minimumX B s τ ≤ Y} = smallXWindow B s Y := by
  ext τ
  simp only [smallXWindow, mem_ofPred_eq, minimumX_le_iff_exists_pair BPositive sPositive]

theorem measurable_minimumX {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    Measurable (minimumX B s) := by
  apply measurable_of_Iic
  intro Y
  have repr : (minimumX B s) ⁻¹' Iic Y =
      ⋃ q : ℤ, ⋃ p : ℤ, {τ | (q ≠ 0 ∨ p ≠ 0) ∧ windingScale B s τ q p ≤ Y} := by
    ext τ
    simp only [mem_preimage, mem_Iic, minimumX_le_iff_exists_pair BPositive sPositive,
      mem_iUnion, mem_ofPred_eq]
  rw [repr]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun p => ?_
  by_cases h : q ≠ 0 ∨ p ≠ 0
  · simpa only [h, true_and] using
      (isClosed_le (windingScale_continuous B s q p) continuous_const).measurableSet
  · simp [h]

private theorem windingScale_sq_absolute (B s τ : ℝ) (q p : ℤ) :
    windingScale B s τ q p ^ 2 =
      |(q : ℝ)| ^ 2 + ((B / s) * |(p : ℝ) - τ * (q : ℝ)|) ^ 2 := by
  simp only [windingScale_sq, mul_pow, sq_abs]

/-- The lower bound √2 holds for every nonzero pair outside the central
interval, not just a minimizing pair. -/
theorem sqrt_two_le_windingScale_off_central {B s τ : ℝ}
    (BPositive : 0 < B) (sPositive : 0 < s) (outside : s / B < |τ|) (unit : |τ| ≤ 1 / 2)
    {q p : ℤ} (nonzero : q ≠ 0 ∨ p ≠ 0) :
    Real.sqrt 2 ≤ windingScale B s τ q p := by
  let c := B / s
  let d := (p : ℝ) - τ * (q : ℝ)
  have cPositive : 0 < c := div_pos BPositive sPositive
  have scaledTau : 1 < c * |τ| := by
    calc
      _ = c * (s / B) := by
        dsimp only [c]
        field_simp [BPositive.ne', sPositive.ne']
      _ < _ := mul_lt_mul_of_pos_left outside cPositive
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  change (Real.sqrt 2) ^ 2 ≤ windingScale B s τ q p ^ 2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), windingScale_sq_absolute]
  change 2 ≤ |(q : ℝ)| ^ 2 + (c * |d|) ^ 2
  by_cases qZero : q = 0
  · have pNonzero : p ≠ 0 := nonzero.resolve_left (fun h => h qZero)
    have pAbs : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs pNonzero
    have displacementAbs : |d| = |(p : ℝ)| := by simp [d, qZero]
    have displacementLarge : 2 * |τ| ≤ |d| := by
      rw [displacementAbs]
      linarith only [pAbs, unit]
    have scaledDisplacement : (2 : ℝ) ≤ c * |d| := calc
      _ ≤ 2 * (c * |τ|) := by linarith only [scaledTau]
      _ = c * (2 * |τ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left displacementLarge cPositive.le
    have squareLe := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg cPositive.le (abs_nonneg d))).mpr scaledDisplacement
    nlinarith only [squareLe, sq_nonneg |(q : ℝ)|]
  · by_cases qOne : |q| = 1
    · have qRealOne : |(q : ℝ)| = 1 := by exact_mod_cast qOne
      have absProduct : |τ * (q : ℝ)| = |τ| := by rw [abs_mul, qRealOne, mul_one]
      have displacementLarge : |τ| ≤ |d| := by
        by_cases pZero : p = 0
        · simp [d, pZero, absProduct]
        · have pAbs : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs pZero
          have triangle : |(p : ℝ)| ≤ |d| + |τ| := by
            rw [← absProduct]
            simpa only [d, sub_add_cancel] using
              abs_add_le ((p : ℝ) - τ * (q : ℝ)) (τ * (q : ℝ))
          linarith only [pAbs, triangle, unit]
      have scaledDisplacement : (1 : ℝ) ≤ c * |d| :=
        scaledTau.le.trans (mul_le_mul_of_nonneg_left displacementLarge cPositive.le)
      have squareLe : 1 ≤ (c * |d|) ^ 2 := by
        simpa only [one_pow] using ((sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1)
          (mul_nonneg cPositive.le (abs_nonneg d))).mpr scaledDisplacement)
      rw [qRealOne, one_pow]
      linarith only [squareLe]
    · have absInt : (2 : ℤ) ≤ |q| := by
        have one := Int.one_le_abs qZero
        omega
      have absReal : (2 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast absInt
      have squareLe := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)).mpr absReal
      nlinarith only [squareLe, sq_nonneg (c * |d|)]

/-- Dirichlet at n=floor √(B/s) supplies a nonzero witness for the
exact upper √(2B/s). Here B/s≥1 ensures n is positive. -/
theorem windingScale_exists_dirichlet {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (ratioOne : 1 ≤ B / s) (τ : ℝ) :
    ∃ q p : ℤ, 0 < q ∧ windingScale B s τ q p ≤ Real.sqrt (2 * B / s) := by
  let c := B / s
  let R := Real.sqrt c
  let n := ⌊R⌋₊
  have cPositive : 0 < c := div_pos BPositive sPositive
  have RPositive : 0 < R := Real.sqrt_pos.2 cPositive
  have RSquare : R ^ 2 = c := Real.sq_sqrt cPositive.le
  have ROne : 1 ≤ R := (sq_le_sq₀ zero_le_one RPositive.le).mp (by rw [one_pow, RSquare]; exact ratioOne)
  have nOne : 1 ≤ n := (Nat.le_floor_iff RPositive.le).mpr (by simpa only [Nat.cast_one] using ROne)
  have nLe : (n : ℝ) ≤ R := Nat.floor_le RPositive.le
  have nPlus : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
  obtain ⟨p, q, qPositive, qLe, approximation⟩ :=
    Real.exists_int_int_abs_mul_sub_le τ (show 0 < n by omega)
  have qPositiveReal : 0 < (q : ℝ) := by exact_mod_cast qPositive
  have qLeReal : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast qLe
  have qAbsLe : |(q : ℝ)| ≤ R := by rw [abs_of_pos qPositiveReal]; exact qLeReal.trans nLe
  have displacement : |(p : ℝ) - τ * (q : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
    rw [abs_sub_comm, mul_comm τ]
    exact approximation
  have scaleDisplacement : c * |(p : ℝ) - τ * (q : ℝ)| ≤ R := calc
    _ ≤ c * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left displacement cPositive.le
    _ = c / ((n : ℝ) + 1) := by ring
    _ ≤ c / R := div_le_div_of_nonneg_left cPositive.le RPositive nPlus.le
    _ = _ := by rw [← RSquare, pow_two, mul_div_cancel_right₀ _ RPositive.ne']
  refine ⟨q, p, qPositive, (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  change windingScale B s τ q p ^ 2 ≤ (Real.sqrt (2 * B / s)) ^ 2
  rw [windingScale_sq_absolute, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two BPositive.le) sPositive.le)]
  change |(q : ℝ)| ^ 2 + (c * |(p : ℝ) - τ * (q : ℝ)|) ^ 2 ≤ 2 * B / s
  calc
    _ ≤ R ^ 2 + R ^ 2 :=
      add_le_add ((sq_le_sq₀ (abs_nonneg _) RPositive.le).mpr qAbsLe)
        ((sq_le_sq₀ (mul_nonneg cPositive.le (abs_nonneg _)) RPositive.le).mpr scaleDisplacement)
    _ = _ := by rw [RSquare]; dsimp only [c]; ring

/-- The attained minimum has both literal bounds of §2.3. -/
theorem minimumX_bounds_off_central {B s τ : ℝ}
    (BPositive : 0 < B) (sPositive : 0 < s) (outside : s / B < |τ|) (unit : |τ| ≤ 1 / 2) :
    Real.sqrt 2 ≤ minimumX B s τ ∧ minimumX B s τ ≤ Real.sqrt (2 * B / s) := by
  obtain ⟨q, p, primitive, eq⟩ := minimumX_attained_primitive BPositive sPositive τ
  have ratioOne : 1 ≤ B / s := by
    calc
      1 = (B / s) * (s / B) := by field_simp [BPositive.ne', sPositive.ne']
      _ ≤ (B / s) * |τ| := mul_le_mul_of_nonneg_left outside.le (div_nonneg BPositive.le sPositive.le)
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg BPositive.le sPositive.le) (unit.trans (by norm_num))
  obtain ⟨q', p', qPositive, scaleUpper⟩ := windingScale_exists_dirichlet BPositive sPositive ratioOne τ
  exact ⟨(sqrt_two_le_windingScale_off_central BPositive sPositive outside unit
    primitive.ne_zero_or_ne_zero).trans_eq eq,
    (minimumX_le_windingScale B s τ (Or.inl qPositive.ne')).trans scaleUpper⟩

end
end KiwiLean.R189.WindingMinimumScale
