module

public import KiwiLean.R192.CountableCloudReplacement
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# R192 §2: exact disintegration at one Bernoulli color

The marked color and the full complementary family are independent
under the actual infinite product. Their joint law is exactly the
product of the remaining-color law and the one Bernoulli measure.
Fubini turns this into a two-value formula, preserving strict
positivity when either value is positive and both probabilities are.
-/

namespace KiwiLean.R192.BernoulliProductSplit

open MeasureTheory ProbabilityTheory Set Classical
open R192.CountableCloudReplacement
open scoped unitInterval

noncomputable section

variable {ι : Type*}

abbrev Rest (i : ι) := {j : ι // j ≠ i}

/-- Restore one color while leaving every complementary color unchanged. -/
def splice (i : ι) (o : Rest i → Prop) (b : Prop) (j : ι) : Prop :=
  if h : j = i then b else o ⟨j, h⟩

@[simp] theorem splice_self (i : ι) (o : Rest i → Prop) (b : Prop) : splice i o b i = b := by
  simp [splice]

@[simp] theorem splice_other (i : ι) (o : Rest i → Prop) (b : Prop)
    (j : ι) (hj : j ≠ i) : splice i o b j = o ⟨j, hj⟩ := by
  simp [splice, hj]

def splitAt (i : ι) (η : ι → Prop) : (Rest i → Prop) × Prop :=
  (fun j => η j, η i)

def joinAt (i : ι) (z : (Rest i → Prop) × Prop) : ι → Prop :=
  splice i z.1 z.2

theorem measurable_splitAt (i : ι) : Measurable (splitAt i) :=
  (Measurable.of_eval (fun j : Rest i => measurable_pi_apply j.1)).prodMk (measurable_pi_apply i)

theorem measurable_joinAt (i : ι) : Measurable (joinAt i) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [joinAt, splice_self] using
      (measurable_snd : Measurable (Prod.snd : (Rest i → Prop) × Prop → Prop))
  · simpa only [joinAt, splice_other _ _ _ _ hj, Function.comp_def] using
      (measurable_pi_apply (⟨j,hj⟩ : Rest i)).comp
        (measurable_fst : Measurable (Prod.fst : (Rest i → Prop) × Prop → (Rest i → Prop)))

theorem measurable_splice (i : ι) (b : Prop) : Measurable (fun o => splice i o b) :=
  (measurable_joinAt i).comp (measurable_id.prodMk measurable_const)

/-- The complementary coordinates together, not just pairwise one
by one, are independent of the distinguished color. -/
theorem splitAt_law (i : ι) (p : I) :
    (propColorLaw ι p).map (splitAt i) =
      (propColorLaw (Rest i) p).prod (bernoulliMeasure True False p) := by
  let m := bernoulliMeasure True False p
  let restrict (η : ι → Prop) (j : Rest i) := η j
  let marked (η : ι → Prop) := η i
  have indiv : ∀ j : ι, Measurable (fun η : ι → Prop => η j) := measurable_pi_apply
  have iid : iIndepFun (fun j : ι => fun η : ι → Prop => η j) (propColorLaw ι p) :=
    iIndepFun_infinitePi (P := fun _ : ι => m) (X := fun _ => id) (fun _ => measurable_id)
  have disjoint : Disjoint (({i} : Set ι)ᶜ) ({i} : Set ι) := by
    rw [Set.disjoint_left]
    exact fun _ notIn inMark => notIn inMark
  have groups := iIndepFun.indepFun_set _ _ disjoint iid indiv
  have indep : IndepFun restrict marked (propColorLaw ι p) :=
    groups.comp measurable_id (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Set ι)))
  have mR : Measurable restrict := Measurable.of_eval (fun j : Rest i => indiv j.1)
  have mM : Measurable marked := indiv i
  have law := (indepFun_iff_map_prod_eq_prod_map_map mR.aemeasurable mM.aemeasurable).mp indep
  have lawRest : (propColorLaw ι p).map restrict = propColorLaw (Rest i) p :=
    Measure.infinitePi_map_restrict' (fun _ : ι => m) («I» := ({i} : Set ι)ᶜ)
  have lawMark : (propColorLaw ι p).map marked = m :=
    Measure.infinitePi_map_eval (fun _ : ι => m) i
  change Measure.map (splitAt i) (propColorLaw ι p) = (propColorLaw (Rest i) p).prod m
  rw [← lawRest, ← lawMark]
  exact law

theorem joinAt_law (i : ι) (p : I) :
    ((propColorLaw (Rest i) p).prod (bernoulliMeasure True False p)).map (joinAt i) =
      propColorLaw ι p := by
  rw [← splitAt_law i p, Measure.map_map (measurable_joinAt i) (measurable_splitAt i)]
  have e : joinAt i ∘ splitAt i = id := by
    funext η j
    by_cases hj : j = i
    · subst j
      simp [joinAt, splitAt]
    · simp [joinAt, splitAt, hj]
  rw [e, Measure.map_id]

/-- The two usual Bernoulli weights on a test of the full marked family. -/
def meanAfterSplice (i : ι) (p : I) (F : (ι → Prop) → ℝ) (o : Rest i → Prop) : ℝ :=
  (p : ℝ) * F (splice i o True) + (1 - (p : ℝ)) * F (splice i o False)

theorem integrate_one_color (i : ι) (p : I) {F : (ι → Prop) → ℝ}
    (mF : Measurable F) (iF : Integrable F (propColorLaw ι p)) :
    ((∫ η, F η ∂propColorLaw ι p) =
      ∫ o, meanAfterSplice i p F o ∂propColorLaw (Rest i) p) ∧
        Integrable (meanAfterSplice i p F) (propColorLaw (Rest i) p) := by
  let ν := propColorLaw (Rest i) p
  let m := bernoulliMeasure True False p
  let J : (Rest i → Prop) × Prop → ℝ := F ∘ joinAt i
  have mapped : Integrable F ((ν.prod m).map (joinAt i)) := by rwa [joinAt_law i p]
  have iJ : Integrable J (ν.prod m) := mapped.comp_measurable (measurable_joinAt i)
  have inner (o : Rest i → Prop) : (∫ b, J (o,b) ∂m) = meanAfterSplice i p F o := by
    simp only [m, integral_bernoulliMeasure, smul_eq_mul, J, Function.comp_def, joinAt, meanAfterSplice]
  constructor
  · calc
      _ = ∫ z, J z ∂ν.prod m := by
        rw [← joinAt_law i p]
        exact integral_map (measurable_joinAt i).aemeasurable mF.aestronglyMeasurable
      _ = ∫ o, ∫ b, J (o,b) ∂m ∂ν := integral_prod J iJ
      _ = _ := integral_congr_ae (ae_of_all ν inner)
  · simpa only [inner, ν] using iJ.integral_prod_left

/-- In each complementary configuration one of the two marked
outcomes gives a positive value. Both colors have positive mass,
so the actual countable-product expectation is positive. -/
theorem integral_pos_of_one_positive_color (i : ι) (p : I)
    (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1) {F : (ι → Prop) → ℝ}
    (mF : Measurable F) (iF : Integrable F (propColorLaw ι p)) (Fnonneg : ∀ η, 0 ≤ F η)
    (onePositive : ∀ o, 0 < F (splice i o True) ∨ 0 < F (splice i o False)) :
    0 < ∫ η, F η ∂propColorLaw ι p := by
  obtain ⟨integralEq, intMean⟩ := integrate_one_color i p mF iF
  have p' : 0 < 1 - (p : ℝ) := sub_pos.mpr p1
  have positive (o : Rest i → Prop) : 0 < meanAfterSplice i p F o := by
    rcases onePositive o with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos p0 h) (mul_nonneg p'.le (Fnonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg p0.le (Fnonneg _)) (mul_pos p' h)
  have support : Function.support (meanAfterSplice i p F) = Set.univ :=
    Set.eq_univ_of_forall (fun o => (positive o).ne')
  rw [integralEq, integral_pos_iff_support_of_nonneg (fun o => (positive o).le) intMean,
    support, measure_univ]
  exact zero_lt_one

/-- The real 0/1 value of the Prop-valued label. -/
def bitValue (b : Prop) : ℝ := if b then 1 else 0

@[simp] theorem bitValue_true : bitValue True = 1 := by simp [bitValue]
@[simp] theorem bitValue_false : bitValue False = 0 := by simp [bitValue]

theorem bitValue_eq_indicator (b : Prop) : bitValue b = R192.BernoulliReplacement.indicator (toBit b) := by
  by_cases h : b <;> simp [bitValue, R192.BernoulliReplacement.indicator, toBit, h]

theorem bitValue_centered_norm_le_one (p : I) (b : Prop) : ‖bitValue b - (p : ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, bitValue]
  split_ifs
  · rw [abs_of_nonneg (sub_nonneg.mpr p.2.2)]
    exact sub_le_self _ p.2.1
  · rw [zero_sub, abs_neg, abs_of_nonneg p.2.1]
    exact p.2.2

/-- The exact centered identity (5) for one designated coordinate
of the infinite product; every other color is integrated over. -/
theorem integral_centered_at (i : ι) (p : I) {F : (ι → Prop) → ℝ}
    (mF : Measurable F) (Funit : ∀ η, F η ∈ Icc (0 : ℝ) 1) :
    (∫ η, (bitValue (η i) - (p : ℝ)) * F η ∂propColorLaw ι p) =
      (p : ℝ) * (1 - (p : ℝ)) *
        (∫ o, F (splice i o True) - F (splice i o False) ∂propColorLaw (Rest i) p) := by
  let G η := (bitValue (η i) - (p : ℝ)) * F η
  have mG : Measurable G :=
    (((measurable_of_countable bitValue).comp (measurable_pi_apply i)).sub measurable_const).mul mF
  have iG : Integrable G (propColorLaw ι p) := by
    apply (integrable_const (1 : ℝ)).mono' mG.aestronglyMeasurable
    apply ae_of_all
    intro η
    have hbit := bitValue_centered_norm_le_one p (η i)
    change ‖(bitValue (η i) - (p : ℝ)) * F η‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (Funit η).1]
    calc
      _ ≤ 1 * F η := mul_le_mul_of_nonneg_right hbit (Funit η).1
      _ ≤ 1 := by simpa only [one_mul] using (Funit η).2
  change (∫ η, G η ∂propColorLaw ι p) = _
  rw [(integrate_one_color i p mG iG).1, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro o
  simp only [meanAfterSplice, G, splice_self, bitValue_true, bitValue_false]
  ring

end
end KiwiLean.R192.BernoulliProductSplit
