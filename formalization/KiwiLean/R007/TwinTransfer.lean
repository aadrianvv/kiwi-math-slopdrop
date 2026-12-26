import KiwiLean.R007.StationaryExponent

/-! # Two independent low comparison fields after paying for two exact areas -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Twin
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {n m : ℕ}

def crossed (x y : ArrayPair m) := ((y.1,x.1),(x.2,y.2))

theorem crossed_law (q : Tilt) (m : ℕ) :
    let μ := pairLaw q m
    MeasurePreserving (fun z : ArrayPair m × ArrayPair m => crossed z.1 z.2)
      (μ.prod μ) (μ.prod μ) := by
  let W := wingLaw q m
  have I : MeasurePreserving id (W.prod W) (W.prod W) := MeasurePreserving.id _
  have J : MeasurePreserving Prod.swap (W.prod W) (W.prod W) := Measure.measurePreserving_swap
  exact (J.prod I).comp (regroup_law W W W W)

def success (E : Set (ArrayPair m)) (x y : ArrayPair m) : Prop :=
  (crossed x y).1 ∈ E ∧ (crossed x y).2 ∈ E

theorem crossed_price (q : Tilt) (E : Set (ArrayPair m)) :
    let μ := pairLaw q m
    (∫ x, μ.real {y | success E x y} ∂μ) = (μ.real E)^2 := by
  intro μ
  have h := (crossed_law q m).measure_preimage
    (Set.to_countable (E ×ˢ E)).measurableSet.nullMeasurableSet
  have he := congrArg ENNReal.toReal h
  rw [←measureReal_def,←measureReal_def,real_sections,measureReal_prod_prod] at he
  rw [sq]
  exact he

def freq (n : ℕ) (H : atArea n → Prop) := (∑ u, yes (H u)) / partCount n
def pairFreq (n : ℕ) (H : atArea n → atArea n → Prop) :=
  (∑ u, ∑ v, yes (H u v)) / partCount n^2

theorem freq_nonneg (H : atArea n → Prop) : 0 ≤ freq n H :=
  div_nonneg (sum_nonneg fun _ _ => yes_nonneg _) (partCount_pos _).le

theorem pair_int (H : atArea n → atArea n → Prop) :
    pairFreq n H = (∑ u, freq n (H u)) / partCount n := by
  rw [pairFreq,freq_def_aux,div_div,sq]
  where
    freq_def_aux : (∑ u, freq n (H u)) = (∑ u, ∑ v, yes (H u v)) / partCount n := by
      simp only [freq, sum_div]

theorem freq_integral (μ : Measure (ArrayPair m)) [IsProbabilityMeasure μ]
    (H : atArea n → Set (ArrayPair m)) :
    ∫ y, freq n (fun u => y ∈ H u) ∂μ = (∑ u, μ.real (H u)) / partCount n := by
  have he (u : atArea n) : (fun y => yes (y ∈ H u)) = (H u).indicator (fun _ => (1:ℝ)) := by
    funext y
    by_cases h : y ∈ H u <;> simp [h,yes]
  have hi (u : atArea n) : Integrable (fun y => yes (y ∈ H u)) μ := by
    rw [he]
    exact (integrable_const _).indicator (Set.to_countable _).measurableSet
  unfold freq
  rw [integral_div,integral_finsetSum _ (fun u _ => hi u)]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [he,integral_indicator_const _ (Set.to_countable _).measurableSet]
  simp

def fits (n m : ℕ) (B : ℝ) :=
  ∀ E : Set (ArrayPair m), freq n (fun u => lowWings m u.val ∈ E) ≤
    B * ((pairLaw (originalTilt n) m).real E + shortCost n)

theorem crossed_upper {B : ℝ} (hb : 0 < B) (h : fits n m B) (E : Set (ArrayPair m)) :
    pairFreq n (fun u v => success E (lowWings m u.val) (lowWings m v.val)) ≤
      B*(B*((pairLaw (originalTilt n) m).real E ^ 2 + shortCost n) + shortCost n) := by
  let f (u : atArea n) := lowWings m u.val
  let μ := pairLaw (originalTilt n) m
  let H (u : atArea n) := {y | success E (f u) y}
  have hh (y : ArrayPair m) :
      freq n (fun u => y ∈ H u) ≤ B*(μ.real {x | success E x y} + shortCost n) :=
    h {x | success E x y}
  have hi : Integrable (fun y => freq n (fun u => y ∈ H u)) μ := by
    apply (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (freq_nonneg _),freq,div_le_one (partCount_pos _)]
    apply (sum_le_sum (s:=univ) (fun u _ => yes_le_one _)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,area_count_eq,mul_one]
  have hj := integral_mono hi (((sections_integrable μ μ
    (fun y => {x | success E x y})).add (integrable_const (shortCost n))).const_mul B) hh
  simp only [Pi.add_apply] at hj
  rw [freq_integral μ H,integral_const_mul,integral_add (sections_integrable μ μ _)
    (integrable_const _),integral_const,probReal_univ,one_smul] at hj
  have hz : (∫ y, μ.real {x | success E x y} ∂μ) = (μ.real E)^2 := by
    have h' := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).measure_preimage
      (Set.to_countable {z : ArrayPair m × ArrayPair m | success E z.1 z.2}).measurableSet.nullMeasurableSet
    have he := congrArg ENNReal.toReal h'
    rw [←measureReal_def,←measureReal_def,real_sections,real_sections] at he
    exact he.trans (crossed_price _ E)
  rw [hz] at hj
  rw [pair_int]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left hj (shortCost n)) hb.le)
  apply (div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) (fun u _ => h (H u))) (partCount_pos _).le).trans_eq
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,area_count_eq]
  have hp := partCount_pos n
  field_simp
  ring

#print axioms crossed_upper
end KiwiLean.R007.Switch.Low.Twin
