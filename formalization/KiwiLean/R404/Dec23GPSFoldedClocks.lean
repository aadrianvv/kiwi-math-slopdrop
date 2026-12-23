import KiwiLean.R404.Dec23GPSConditionalMarks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The exact independent mark *behind every time at once*. Slice a
uniform number at its median to read its initial color, then fold the two
half intervals onto the unit interval. The residual is uniform even after
the full initial color is given. This is the one-site physical input for
a marked point process, not merely a one-time Bernoulli approximation. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

def folded (u : Bias) : Bias :=
  ⟨|2*u.val-1|,abs_nonneg _,abs_le.mpr ⟨by linarith [u.property.1],by linarith [u.property.2]⟩⟩
theorem measurable_folded : Measurable folded := by
  apply Measurable.subtype_mk
  exact (show Continuous (fun u : Bias => |(2:ℝ)*u.val-1|) by fun_prop).measurable

def lowerEnd (q : Bias) : Bias := ⟨(1-q.val)/2,by linarith [q.property.2],by linarith [q.property.1]⟩
def upperEnd (q : Bias) : Bias := ⟨(1+q.val)/2,by linarith [q.property.1],by linarith [q.property.2]⟩
def colorBit (b : Bool) : Set Bias := threshold half ⁻¹' {b}
def scalarHalf : ℝ≥0∞ := ENNReal.ofReal (1/2:ℝ)

theorem folded_slice (b : Bool) :
    ((volume:Measure Bias).restrict (colorBit b)).map folded = scalarHalf • (volume : Measure Bias) := by
  apply Measure.ext_of_Iic
  intro q
  rw [Measure.map_apply measurable_folded measurableSet_Iic,Measure.restrict_apply (measurable_folded measurableSet_Iic),
    Measure.smul_apply,smul_eq_mul,unitInterval.volume_Iic,scalarHalf,← ENNReal.ofReal_mul (by norm_num)]
  cases b
  · have E : folded ⁻¹' Iic q ∩ colorBit false = Ioc half (upperEnd q) := by
      ext u
      change ((|2*u.val-1| ≤ q.val) ∧ decide (u ≤ half)=false) ↔ _
      rw [decide_eq_false_iff_not,not_le,abs_le]
      constructor
      · rintro ⟨⟨_,hi⟩,lo⟩; exact ⟨lo,by change u.val≤(1+q.val)/2; linarith⟩
      · rintro ⟨lo,hi⟩
        change (1/2:ℝ)<u.val at lo
        change u.val≤(1+q.val)/2 at hi
        exact ⟨⟨by linarith [q.property.1],by linarith⟩,lo⟩
    rw [E,unitInterval.volume_Ioc]
    congr 1
    change (1+q.val)/2-1/2 = _
    ring
  · have E : folded ⁻¹' Iic q ∩ colorBit true = Icc (lowerEnd q) half := by
      ext u
      change ((|2*u.val-1| ≤ q.val) ∧ decide (u ≤ half)=true) ↔ _
      rw [decide_eq_true_eq,abs_le]
      change ((-q.val ≤ 2*u.val-1 ∧ 2*u.val-1 ≤ q.val) ∧ u.val≤1/2) ↔ (1-q.val)/2≤u.val ∧ u.val≤1/2
      constructor
      · rintro ⟨⟨lo,_⟩,hi⟩; exact ⟨by linarith,hi⟩
      · rintro ⟨lo,hi⟩; exact ⟨⟨by linarith,by linarith [q.property.1]⟩,hi⟩
    rw [E,unitInterval.volume_Icc]
    congr 1
    change 1/2-(1-q.val)/2 = _
    ring

def foldedPair (u : Bias) : Bool × Bias := (threshold half u,folded u)
theorem bern_half_single (b : Bool) : bern half {b} = scalarHalf := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  change (bern half).real {b} = _
  cases b <;> norm_num [half]

theorem folded_pair_preserving :
    MeasurePreserving foldedPair (volume : Measure Bias) ((bern half).prod volume) := by
  have pm : Measurable foldedPair := (measurable_threshold half).prodMk measurable_folded
  refine ⟨pm,Measure.ext_prod (fun {s} {t} _ ht => ?_)⟩
  let μ : Measure (Bool × Bias) := (volume:Measure Bias).map foldedPair
  let ν : Measure (Bool × Bias) := (bern half).prod volume
  have per (b : Bool) : μ ({b} ×ˢ t) = ν ({b} ×ˢ t) := by
    change (volume.map foldedPair) ({b} ×ˢ t) = ((bern half).prod volume) ({b} ×ˢ t)
    rw [Measure.map_apply pm ((measurableSet_singleton b).prod ht),Measure.prod_prod,bern_half_single]
    have E : foldedPair ⁻¹' ({b} ×ˢ t) = folded ⁻¹' t ∩ colorBit b := by ext u; simp [foldedPair,colorBit,and_comm]
    rw [E,← Measure.restrict_apply (measurable_folded ht),← Measure.map_apply measurable_folded ht,folded_slice]
    rfl
  change μ (s ×ˢ t) = ν (s ×ˢ t)
  have both : Disjoint (({false}:Set Bool) ×ˢ t) ({true} ×ˢ t) := by
    rw [Set.disjoint_left]; rintro ⟨b,z⟩ ⟨f,_⟩ ⟨h,_⟩; exact Bool.false_ne_true (f.symm.trans h)
  by_cases f : false ∈ s <;> by_cases y : true ∈ s
  · have E : s ×ˢ t = ({false} ×ˢ t) ∪ ({true} ×ˢ t) := by ext ⟨b,z⟩; cases b <;> simp [f,y]
    rw [E,measure_union both ((measurableSet_singleton true).prod ht),measure_union both ((measurableSet_singleton true).prod ht),per,per]
  · have E : s = {false} := by ext b; cases b <;> simp [f,y]
    exact E ▸ per false
  · have E : s = {true} := by ext b; cases b <;> simp [f,y]
    exact E ▸ per true
  · have E : s = ∅ := by ext b; cases b <;> simp [f,y]
    simp [E]

#print axioms folded_slice
#print axioms folded_pair_preserving
end KiwiLean.R404.Triangular.GPSMarks
