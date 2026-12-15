module

public import KiwiLean.R400.FixedCriticalLocalization
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Fixed-count Goldberg: uniqueness and simplicity of the stationarity root

FIXED-COUNTS.md §2 concludes by Rouché that Q has at most one
possible critical zero and that it is simple. Here the same
conclusion follows by Banach contraction on the |z|≤2 disk, after
the independent localization on the actual large disk. The
condition ‖S‖<1 is the source's strict orthocenter hypothesis.
-/

namespace KiwiLean.R400.FixedCriticalContraction

open Set Filter Metric
open scoped Topology
open FixedCriticalLocalization
noncomputable section

def cubicDerivative (m : UnitMarks) (z : ℂ) : ℂ :=
  (z-m.b) * (z-m.c) + (z-m.a) * (z-m.c) + (z-m.a) * (z-m.b)

theorem cubic_hasDerivAt (m : UnitMarks) (z : ℂ) :
    HasDerivAt m.cubic (cubicDerivative m z) z := by
  have a := (hasDerivAt_id z).sub_const m.a
  have b := (hasDerivAt_id z).sub_const m.b
  have c := (hasDerivAt_id z).sub_const m.c
  convert (a.mul b).mul c using 1
  · rfl
  · simp only [cubicDerivative, id_eq, one_mul, mul_one, Pi.mul_apply]
    ring

theorem cubicDerivative_norm_le (m : UnitMarks) (z : ℂ) :
    ‖cubicDerivative m z‖ ≤ 3 * (‖z‖+1)^2 := by
  have a : ‖z-m.a‖ ≤ ‖z‖+1 := by simpa only [m.normA] using norm_sub_le z m.a
  have b : ‖z-m.b‖ ≤ ‖z‖+1 := by simpa only [m.normB] using norm_sub_le z m.b
  have c : ‖z-m.c‖ ≤ ‖z‖+1 := by simpa only [m.normC] using norm_sub_le z m.c
  rw [cubicDerivative]
  calc
    _ ≤ ‖(z-m.b)*(z-m.c) + (z-m.a)*(z-m.c)‖ + ‖(z-m.a)*(z-m.b)‖ := norm_add_le _ _
    _ ≤ ‖(z-m.b)*(z-m.c)‖ + ‖(z-m.a)*(z-m.c)‖ + ‖(z-m.a)*(z-m.b)‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ (‖z‖+1)*(‖z‖+1) + (‖z‖+1)*(‖z‖+1) + (‖z‖+1)*(‖z‖+1) := by
      simp only [norm_mul]
      gcongr
    _ = _ := by ring

def quotientDerivative (m : UnitMarks) (z : ℂ) : ℂ :=
  (m.cubic z - (z - m.centerSum) * cubicDerivative m z) / (m.cubic z)^2

private theorem quotient_hasDerivAt (m : UnitMarks) {z : ℂ} (nz : m.cubic z ≠ 0) :
    HasDerivAt (fun z => (z-m.centerSum) / m.cubic z) (quotientDerivative m z) z := by
  convert ((hasDerivAt_id z).sub_const m.centerSum).div (cubic_hasDerivAt m z) nz using 1
  · rfl
  · simp only [quotientDerivative, id_eq, one_mul]

private theorem quotientDerivative_norm_le (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {z : ℂ} (near : ‖z‖ ≤ 1/39) : ‖quotientDerivative m z‖ ≤ 128 := by
  have low := cubic_norm_lower m near
  have cap : ‖m.cubic z‖ ≤ 8 := (cubic_norm_upper m z).trans (by
    calc
      _ ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by norm_num)
  have dev : ‖cubicDerivative m z‖ ≤ 12 := (cubicDerivative_norm_le m z).trans
    (by rw [show (12:ℝ) = 3*2^2 by norm_num]; gcongr; linarith)
  have num : ‖z-m.centerSum‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have top : ‖m.cubic z - (z - m.centerSum) * cubicDerivative m z‖ ≤ 32 := by
    calc
      _ ≤ ‖m.cubic z‖ + ‖(z - m.centerSum) * cubicDerivative m z‖ := norm_sub_le _ _
      _ ≤ 8 + 2*12 := by rw [norm_mul]; gcongr
      _ = _ := by norm_num
  have lhs : 0 < ‖m.cubic z‖ := by linarith
  rw [quotientDerivative, norm_div, norm_pow]
  apply (div_le_iff₀ (pow_pos lhs 2)).2
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ ‖m.cubic z‖ by linarith) 2
  norm_num at sq
  linarith

def epsilonDerivative (m : UnitMarks) (R : ℝ) (z : ℂ) : ℂ :=
  ((R : ℂ)^4)⁻¹ * (quotientDerivative m (scaledArgument R z) * (1 / ((R : ℂ)^2)))

private theorem epsilon_hasDerivAt (m : UnitMarks) {R : ℝ} (radius : 39 ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    HasDerivAt (epsilon m R) (epsilonDerivative m R z) z := by
  have near := norm_scale_le radius hz
  have nz : m.cubic (scaledArgument R z) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/10) (cubic_norm_lower m near))
  have scale : HasDerivAt (scaledArgument R) (1 / ((R : ℂ)^2)) z :=
    (hasDerivAt_id z).div_const _
  exact ((quotient_hasDerivAt m nz).comp z scale).const_mul _

private theorem inv_fourth_small {R : ℝ} (radius : 39 ≤ R) :
    (R^4)⁻¹ ≤ 1/2000000 := by
  have four : (39:ℝ)^4 ≤ R^4 := pow_le_pow_left₀ (by norm_num) radius 4
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at four ⊢; linarith)

private theorem epsilonDerivative_norm_le (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖epsilonDerivative m R z‖ ≤ 128 / 2000000 := by
  have rp : 0 < R := by linarith
  have Rsq : (1:ℝ) ≤ R^2 := by nlinarith
  have small : 1/R^2 ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) Rsq
  have inner := quotientDerivative_norm_le m sumBound (norm_scale_le radius hz)
  have inv4 := inv_fourth_small radius
  rw [epsilonDerivative, norm_mul, norm_mul, norm_inv, norm_div, norm_one, norm_pow,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
  calc
    _ ≤ (1/2000000 : ℝ) * (128 * 1) := by gcongr
    _ = _ := by ring

private theorem epsilon_tiny (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖epsilon m R z‖ ≤ 2 / 2000000 := by
  apply (epsilon_norm_le m sumBound radius hz).trans
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using inv_fourth_small radius)
    (by norm_num)

def correctionDerivative (m : UnitMarks) (R : ℝ) (z : ℂ) : ℂ :=
  epsilonDerivative m R z * m.cubic z + epsilon m R z * cubicDerivative m z

theorem correctionMap_hasDerivAt (m : UnitMarks) {R : ℝ} (radius : 39 ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) : HasDerivAt (correctionMap m R) (correctionDerivative m R z) z :=
  ((epsilon_hasDerivAt m radius hz).mul (cubic_hasDerivAt m z)).const_add _

theorem correctionDerivative_norm_le_half (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖correctionDerivative m R z‖ ≤ 1/2 := by
  have big : ‖z‖ ≤ R := hz.trans (by linarith)
  have np : ‖m.cubic z‖ ≤ 27 := (cubic_norm_upper m z).trans (by
    rw [show (27:ℝ) = 3^3 by norm_num]
    gcongr; linarith)
  have dp : ‖cubicDerivative m z‖ ≤ 27 := (cubicDerivative_norm_le m z).trans (by
    rw [show (27:ℝ) = 3*3^2 by norm_num]
    gcongr; linarith)
  have de := epsilonDerivative_norm_le m sumBound radius big
  have en := epsilon_tiny m sumBound radius big
  rw [correctionDerivative]
  calc
    _ ≤ ‖epsilonDerivative m R z * m.cubic z‖ + ‖epsilon m R z * cubicDerivative m z‖ :=
      norm_add_le _ _
    _ ≤ (128/2000000)*27 + (2/2000000)*27 := by rw [norm_mul, norm_mul]; gcongr
    _ ≤ _ := by norm_num

theorem correctionMap_norm_lt_two (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖correctionMap m R z‖ < 2 := by
  have en := epsilon_tiny m sumBound radius (hz.trans (by linarith))
  have np : ‖m.cubic z‖ ≤ 27 := (cubic_norm_upper m z).trans (by
    rw [show (27:ℝ) = 3^3 by norm_num]
    gcongr; linarith)
  rw [correctionMap]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul]
  exact (add_le_add sumBound (by gcongr : ‖epsilon m R z‖ * ‖m.cubic z‖ ≤ (2/2000000)*27)).trans_lt
    (by norm_num)

theorem correctionMap_lipschitz (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) :
    LipschitzOnWith (1/2) (correctionMap m R) (closedBall (0 : ℂ) 2) := by
  apply (convex_closedBall (0:ℂ) 2).lipschitzOnWith_of_nnnorm_deriv_le
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (correctionMap_hasDerivAt m radius (hz.trans (by linarith))).differentiableAt
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    change ‖deriv (correctionMap m R) z‖ ≤ (1/2 : ℝ)
    rw [(correctionMap_hasDerivAt m radius (hz.trans (by linarith))).deriv]
    exact correctionDerivative_norm_le_half m sumBound radius hz

private theorem correctionMap_exists_fixed (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) :
    ∃ z : ℂ, ‖z‖ ≤ 2 ∧ correctionMap m R z = z := by
  let B := closedBall (0:ℂ) 2
  have : Nonempty B := ⟨0, mem_closedBall_self (by norm_num)⟩
  have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let F : B → B := fun z => ⟨correctionMap m R z, by
    have hz : ‖(z:ℂ)‖ ≤ 2 := by simpa only [B, mem_closedBall, dist_zero_right] using z.2
    rw [mem_closedBall, dist_zero_right]
    exact (correctionMap_norm_lt_two m sumBound radius hz).le⟩
  have contraction : ContractingWith (1/2) F := by
    refine ⟨by norm_num, ?_⟩
    apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    exact (correctionMap_lipschitz m sumBound radius).dist_le_mul x x.2 y y.2
  let z := contraction.fixedPoint_isFixedPt
  refine ⟨(ContractingWith.fixedPoint F contraction : B), ?_, congrArg Subtype.val z⟩
  simpa only [B, mem_closedBall, dist_zero_right] using (ContractingWith.fixedPoint F contraction).2

/-- The exact stationary Q has a unique zero in the radius-R disk
away from the marks. The strict orthocenter bound excludes coincidences
with a pole; the proof is contractive, not a zero-count axiom. -/
theorem stationarityQ_existsUnique_zero (m : UnitMarks) (sumStrict : ‖m.centerSum‖ < 1)
    {R : ℝ} (radius : 39 ≤ R) :
    ∃! z : ℂ, ‖z‖ < R ∧ m.cubic z ≠ 0 ∧ stationarityQ m R z = 0 := by
  obtain ⟨x, xn, xf⟩ := correctionMap_exists_fixed m sumStrict.le radius
  have xNZ : m.cubic x ≠ 0 := by
    intro pole
    rw [correctionMap, pole, mul_zero, add_zero] at xf
    have xsmall : ‖x‖ < 1 := by simpa only [xf] using sumStrict
    exact (cubic_ne_zero_in_unit m xsmall) pole
  refine ⟨x, ⟨xn.trans_lt (by linarith), xNZ,
    (stationarityQ_zero_iff_fixed m R xNZ).2 xf⟩, ?_⟩
  rintro y ⟨yr, yNZ, yz⟩
  have yf := (stationarityQ_zero_iff_fixed m R yNZ).1 yz
  have yn := (fixedPoint_norm_lt_two m sumStrict.le radius yr.le yf).le
  have xm : x ∈ closedBall (0:ℂ) 2 := by simpa only [mem_closedBall, dist_zero_right] using xn
  have ym : y ∈ closedBall (0:ℂ) 2 := by simpa only [mem_closedBall, dist_zero_right] using yn
  have discrepancy := (correctionMap_lipschitz m sumStrict.le radius).dist_le_mul y ym x xm
  rw [yf, xf] at discrepancy
  change dist y x ≤ (1/2 : ℝ) * dist y x at discrepancy
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := x)])

/-- Every such stationary zero is simple, so a critical point giving
both Q(x)=0 and Q′(x)=0 is impossible under these exact premises. -/
theorem stationarityQ_deriv_ne_zero (m : UnitMarks) (sumBound : ‖m.centerSum‖ ≤ 1)
    {R : ℝ} (radius : 39 ≤ R) {x : ℂ} (xr : ‖x‖ ≤ R)
    (xNZ : m.cubic x ≠ 0) (zero : stationarityQ m R x = 0) :
    deriv (stationarityQ m R) x ≠ 0 := by
  have fixed := (stationarityQ_zero_iff_fixed m R xNZ).1 zero
  have xn := (fixedPoint_norm_lt_two m sumBound radius xr fixed).le
  have D := correctionMap_hasDerivAt m radius xr
  have Dsmall := correctionDerivative_norm_le_half m sumBound radius xn
  have notOne : correctionDerivative m R x - 1 ≠ 0 := by
    intro eq
    have one := sub_eq_zero.mp eq
    rw [one, norm_one] at Dsmall
    norm_num at Dsmall
  have differential := (D.sub (hasDerivAt_id x)).div (cubic_hasDerivAt m x) xNZ
  have localEq : stationarityQ m R =ᶠ[𝓝 x]
      (fun y => (correctionMap m R y - y) / m.cubic y) := by
    filter_upwards [(cubic_hasDerivAt m x).continuousAt.eventually_ne xNZ] with y ny
    exact (eq_div_iff ny).2 (stationarityQ_mul_cubic m R ny)
  have result := (differential.congr_of_eventuallyEq localEq).deriv
  rw [result, Pi.sub_apply, fixed, id_eq, sub_self, zero_mul, sub_zero]
  exact div_ne_zero (mul_ne_zero notOne xNZ) (pow_ne_zero _ xNZ)

end
end KiwiLean.R400.FixedCriticalContraction
