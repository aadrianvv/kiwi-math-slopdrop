import KiwiLean.R007.RoundingMSE
/-! The fractional remainder of an exponential count has the same
conditional law in every integer cell. This is stronger than an
unconditional variance estimate; in particular exact-size integer
conditioning cannot introduce a bias in the fractional errors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

def cellRemainder (h:ℝ) (m:ℕ):Measure ℝ:=
  (unitExp.restrict ((rounded h)⁻¹'({m}:Set ℕ))).map (roundingLoss h)

theorem loss_cell_set (h:ℝ) (hh:0<h) (m:ℕ) (t:ℝ):
    ((roundingLoss h)⁻¹'(Iio t) ∩ (rounded h)⁻¹'({m}:Set ℕ)) =ᵐ[unitExp]
    Ico ((m:ℝ)*h) ((m:ℝ)*h+min h (max 0 t)) := by
  filter_upwards [unitExp_nonnegative] with x hx
  apply propext
  change (x-h*(rounded h x:ℝ)<t ∧ rounded h x=m) ↔ _
  have E:rounded h x=m↔(m:ℝ)*h≤x ∧ x<((m:ℝ)+1)*h:=by
    unfold rounded
    rw [Nat.floor_eq_iff (div_nonneg hx hh.le),le_div_iff₀ hh,div_lt_iff₀ hh]
  change _ ↔ (m:ℝ)*h≤x ∧ x<(m:ℝ)*h+min h (max 0 t)
  constructor
  · rintro ⟨A,J⟩
    rw [J] at A
    have H:=E.mp J
    refine ⟨H.1,?_⟩
    rw [add_min,lt_min_iff]
    exact ⟨by linarith only [H.2],by linarith only [A,le_max_right (0:ℝ) t]⟩
  · rintro ⟨A,B⟩
    rw [add_min,lt_min_iff] at B
    have H:=E.mpr ⟨A,by linarith only [B.1]⟩
    refine ⟨?_,H⟩
    rw [H]
    have T:0<t:=by
      by_contra! h
      rw [max_eq_left h] at B
      linarith only [B.2,A]
    rw [max_eq_right T.le] at B
    linarith only [B.2]

theorem cellRemainder_cdf (h:ℝ) (hh:0<h) (m:ℕ) (t:ℝ):
    (cellRemainder h m).real (Iio t)=
      Real.exp (-((m:ℝ)*h))*(1-Real.exp (-min h (max 0 t))) := by
  let a:ℝ:=(m:ℝ)*h
  let b:ℝ:=min h (max 0 t)
  have a0:0≤a:=by dsimp [a];positivity
  have b0:0≤b:=le_min hh.le (le_max_left _ _)
  have S:Ico a (a+b)=Iio (a+b) \ Iio a:=by ext x;simp [Set.mem_Ico]
  unfold cellRemainder
  rw [measureReal_def,Measure.map_apply (measurable_roundingLoss h) measurableSet_Iio,
    Measure.restrict_apply ((measurable_roundingLoss h) measurableSet_Iio),
    measure_congr (loss_cell_set h hh m t)]
  change unitExp.real (Ico a (a+b))=_
  rw [S,measureReal_sdiff (Iio_subset_Iio (by linarith)) measurableSet_Iio,
    unitExp_prefix (add_nonneg a0 b0),unitExp_prefix a0,neg_add,Real.exp_add]
  change 1-Real.exp (-a)*Real.exp (-b)-(1-Real.exp (-a))=Real.exp (-a)*(1-Real.exp (-b))
  ring

/-- Entire finite measures on the fractional real residual, not just
their means or tails. The right-hand measure is the zero-count cell. -/
theorem law_in_every_cell (h:ℝ) (hh:0<h) (m:ℕ):
    cellRemainder h m=ENNReal.ofReal (Real.exp (-((m:ℝ)*h))) • cellRemainder h 0 := by
  let w:=Real.exp (-((m:ℝ)*h))
  have C (t:ℝ):(cellRemainder h m).real (Iio t)=w*(cellRemainder h 0).real (Iio t):=by
    rw [cellRemainder_cdf h hh m,cellRemainder_cdf h hh 0];simp [w]
  let μ:=cellRemainder h m
  let ν:=cellRemainder h 0
  let : IsFiniteMeasure μ:=by dsimp [μ,cellRemainder];infer_instance
  let : IsFiniteMeasure ν:=by dsimp [ν,cellRemainder];infer_instance
  apply Measure.ext_of_Ico
  intro a b hab
  have E:Ico a b=Iio b \ Iio a:=by ext x;simp [Set.mem_Ico]
  have V:μ.real (Ico a b)=w*ν.real (Ico a b):=by
    rw [E,measureReal_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio,
      measureReal_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio,C b,C a,mul_sub]
  change μ (Ico a b)=(ENNReal.ofReal w • ν) (Ico a b)
  rw [Measure.smul_apply,smul_eq_mul,←ofReal_measureReal (μ:=μ) (measure_ne_top μ _),V,
    ENNReal.ofReal_mul (Real.exp_pos _).le,ofReal_measureReal (measure_ne_top ν _)]

#print axioms cellRemainder_cdf
#print axioms law_in_every_cell
end KiwiLean.R007.BlockFourier
