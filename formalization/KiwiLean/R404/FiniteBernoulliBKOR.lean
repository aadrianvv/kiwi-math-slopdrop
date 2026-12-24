import KiwiLean.R404.FiniteBernoulliBK
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! R404: OR of independent finer bits extends finite BK to all
Bernoulli parameters. Infinite product projections identify the laws
exactly. Repetition uses the union of the previous witnesses. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical unitInterval

namespace KiwiLean.R404

universe u

/-- Two-bit local refinement of one site. -/
def boolPairOr (a : Bool → Bool) : Bool := a false || a true

/-- The projections read disjoint blocks of the full product cube. -/
def colorPairOr {α : Type*} (a : α × Bool → Bool) (i : α) : Bool :=
  boolPairOr (fun b => a (i, b))

private theorem preimage_boolPairOr_false :
    boolPairOr ⁻¹' ({false} : Set Bool) = {fun _ => false} := by
  ext x
  constructor
  · intro hx
    have H : x false = false ∧ x true = false := Bool.or_eq_false_iff.mp hx
    exact Set.mem_singleton_iff.mpr (funext fun b => Bool.rec H.1 H.2 b)
  · intro hx
    have H : x = (fun _ => false) := hx
    subst x
    rfl

theorem finiteColorLaw_boolPairOr {p q : Set.Icc (0 : ℝ) 1}
    (h : 1 - (1 - (q : ℝ))^2 = (p : ℝ)) :
    (finiteColorLaw q).map boolPairOr = bernoulliMeasure true false p := by
  let μ : Measure Bool := (finiteColorLaw q).map boolPairOr
  let ν : Measure Bool := bernoulliMeasure true false p
  have hm : Measurable boolPairOr := measurable_of_countable _
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hf : μ.real {false} = ν.real {false} := by
    change μ.real {false} = (bernoulliMeasure true false p).real {false}
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) (by simp)]
    change ((finiteColorLaw q).map boolPairOr {false}).toReal = _
    rw [Measure.map_apply hm (measurableSet_singleton _), preimage_boolPairOr_false,
      finiteColorLaw, Measure.infinitePi_eq_pi, Measure.pi_singleton]
    have hQ : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
        (by simp) (by simp)
    simp only [Fintype.prod_bool, ENNReal.toReal_mul, ← measureReal_def, hQ]
    linarith only [h, pow_two (1 - (q : ℝ))]
  have ht : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by
    ext x; cases x <;> simp
  change μ = ν
  apply Measure.ext_of_singleton
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  · cases b with
    | false => exact hf
    | true =>
      change μ.real {true} = ν.real {true}
      rw [ht, measureReal_compl (measurableSet_singleton _),
        measureReal_compl (measurableSet_singleton _), probReal_univ, probReal_univ, hf]

theorem measurePreserving_colorPairOr {α : Type*} [Fintype α]
    {p q : Set.Icc (0 : ℝ) 1} (h : 1 - (1 - (q : ℝ))^2 = (p : ℝ)) :
    MeasurePreserving (colorPairOr (α := α)) (finiteColorLaw q) (finiteColorLaw p) := by
  have hm : Measurable boolPairOr := measurable_of_countable _
  refine ⟨measurable_of_countable _, ?_⟩
  let e := MeasurableEquiv.curry α Bool Bool
  change (finiteColorLaw q).map ((fun x i => boolPairOr (x i)) ∘ e) = _
  rw [← Measure.map_map]
  · have hh := Measure.infinitePi_map_curry
      (fun (_ : α) (_ : Bool) => bernoulliMeasure true false q)
    change (finiteColorLaw q).map e =
      Measure.infinitePi (fun _ : α => finiteColorLaw q) at hh
    rw [hh, Measure.infinitePi_map_pi _ (fun _ => hm)]
    change Measure.infinitePi (fun _ : α => (finiteColorLaw q).map boolPairOr) =
      Measure.infinitePi (fun _ : α => bernoulliMeasure true false p)
    simp only [finiteColorLaw_boolPairOr h]
  · exact Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i))
  · exact e.measurable

private theorem colorPairOr_monotone {α : Type*} {a b : α × Bool → Bool}
    (h : colorBelow a b) : colorBelow (colorPairOr a) (colorPairOr b) := by
  intro i hi
  change boolPairOr (fun t => a (i, t)) = true
  change boolPairOr (fun t => b (i, t)) = true at hi
  rcases Bool.or_eq_true_iff.mp hi with hf | ht
  · exact Bool.or_eq_true_iff.mpr (Or.inl (h (i, false) hf))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (h (i, true) ht))

private theorem colorPairOr_disjointOccurrence_subset {α : Type*} (A B : Set (α → Bool)) :
    colorPairOr ⁻¹' disjointColorOccurrence A B ⊆
      disjointColorOccurrence (colorPairOr ⁻¹' A) (colorPairOr ⁻¹' B) := by
  rintro a ⟨W, V, hd, hW, hV⟩
  refine ⟨Prod.fst ⁻¹' W, Prod.fst ⁻¹' V, hd.preimage _, ?_, ?_⟩
  · intro b hb
    apply hW
    intro i hi
    change (b (i, false) || b (i, true)) = (a (i, false) || a (i, true))
    rw [hb (x := (i, false)) hi, hb (x := (i, true)) hi]
  · intro b hb
    apply hV
    intro i hi
    change (b (i, false) || b (i, true)) = (a (i, false) || a (i, true))
    rw [hb (x := (i, false)) hi, hb (x := (i, true)) hi]

private def ColorBK (p : Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ (α : Type u) [Fintype α] (A B : Set (α → Bool)),
    IncreasingColors A → IncreasingColors B →
    (finiteColorLaw p).real (disjointColorOccurrence A B) ≤
      (finiteColorLaw p).real A * (finiteColorLaw p).real B

private theorem colorBK_or {p q : Set.Icc (0 : ℝ) 1}
    (h : 1 - (1 - (q : ℝ))^2 = (p : ℝ)) (hq : ColorBK.{u} q) : ColorBK.{u} p := by
  intro α _ A B hA hB
  have m := measurePreserving_colorPairOr (α := α) h
  have hm (C : Set (α → Bool)) :
      (finiteColorLaw p).real C = (finiteColorLaw q).real (colorPairOr ⁻¹' C) := by
    rw [← m.map_eq, measureReal_def, Measure.map_apply m.measurable
      (Set.to_countable _).measurableSet, measureReal_def]
  rw [hm, hm A, hm B]
  apply (measureReal_mono (colorPairOr_disjointOccurrence_subset A B)).trans
  exact hq (α × Bool) _ _ (fun _ _ hn hb => hA hn (colorPairOr_monotone hb))
    (fun _ _ hn hb => hB hn (colorPairOr_monotone hb))

private theorem colorBK_grow (n : ℕ) {p : Set.Icc (0 : ℝ) 1}
    (hp : (p : ℝ) ≤ 1 - (1/2 : ℝ)^(n+1)) : ColorBK.{u} p := by
  induction n generalizing p with
  | zero =>
    intro α _ A B hA hB
    exact finiteColorLaw_BK_half p (by norm_num at hp ⊢; linarith) hA hB
  | succ n ih =>
    let s := Real.sqrt (1 - (p : ℝ))
    have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
    have hs₂ : s^2 = 1 - (p : ℝ) := Real.sq_sqrt (sub_nonneg.mpr p.property.2)
    have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [p.property.1])
    let q : Set.Icc (0 : ℝ) 1 := ⟨1 - s, sub_nonneg.mpr hs₁, by linarith⟩
    have he : 1 - (1 - (q : ℝ))^2 = (p : ℝ) := by
      change 1 - (1-(1-s))^2 = _
      nlinarith only [hs₂]
    apply colorBK_or he (ih ?_)
    change 1 - s ≤ _
    have hpow : ((1/2 : ℝ)^(n+1))^2 ≤ (1/2 : ℝ)^(n+1+1) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : 0 ≤ (1/2 : ℝ)^(n+1) := by positivity
    have hsq : ((1/2 : ℝ)^(n+1))^2 ≤ s^2 := hpow.trans (by linarith only [hp, hs₂])
    have hle : (1/2 : ℝ)^(n+1) ≤ s := (sq_le_sq₀ hpos hs₀).mp hsq
    linarith only [hle]

/-- Native finite-site BK. No geometric or scaling-limit assumption. -/
theorem finiteColorLaw_BK {α : Type u} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    {A B : Set (α → Bool)} (hA : IncreasingColors A) (hB : IncreasingColors B) :
    (finiteColorLaw p).real (disjointColorOccurrence A B) ≤
      (finiteColorLaw p).real A * (finiteColorLaw p).real B := by
  rcases p.property.2.lt_or_eq with hp | hp
  · have he : ∀ᶠ n : ℕ in atTop, (1/2 : ℝ)^n < 1 - (p : ℝ) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num))
        (Iio_mem_nhds (sub_pos.mpr hp))
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    have h := colorBK_grow.{u} n (p := p) (by have H := hn (n+1) (by omega); linarith)
    exact h α A B hA hB
  · have hm : finiteColorLaw (α := α) p = Measure.dirac (fun _ : α => true) := by
      have h : p = 1 := Subtype.ext hp
      rw [h, finiteColorLaw]
      simp only [bernoulliMeasure_one, Measure.infinitePi_dirac]
    let a : α → Bool := fun _ => true
    have hdir (C : Set (α → Bool)) : (Measure.dirac a).real C = if a ∈ C then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      by_cases h : a ∈ C <;> simp [h]
    rw [hm]
    change (Measure.dirac a).real _ ≤ (Measure.dirac a).real A * (Measure.dirac a).real B
    simp only [hdir]
    by_cases h : a ∈ disjointColorOccurrence A B
    · have hAB : a ∈ A ∧ a ∈ B := by
        obtain ⟨W, V, _, hW, hV⟩ := h
        exact ⟨hW (Set.eqOn_refl a W), hV (Set.eqOn_refl a V)⟩
      simp [h, hAB.1, hAB.2]
    · by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [h, ha, hb]

/-- Simultaneous disjoint witnesses of an increasing event. -/
def repeatedColorOccurrence {α : Type*} (A : Set (α → Bool)) (n : ℕ) : Set (α → Bool) :=
  {a | ∃ W : Fin n → Set α, Pairwise (fun i j => Disjoint (W i) (W j)) ∧
    ∀ i, ColorForces (W i) a A}

theorem IncreasingColors.repeatedColorOccurrence {α : Type*} {A : Set (α → Bool)}
    (hA : IncreasingColors A) (n : ℕ) : IncreasingColors (repeatedColorOccurrence A n) := by
  rintro b a ⟨W, hd, hW⟩ h
  exact ⟨W, hd, fun i => (hW i).of_colorBelow hA h⟩

private theorem repeatedColorOccurrence_succ_subset {α : Type*}
    (A : Set (α → Bool)) (n : ℕ) :
    repeatedColorOccurrence A (n+1) ⊆ disjointColorOccurrence (repeatedColorOccurrence A n) A := by
  rintro a ⟨W, hd, hW⟩
  refine ⟨⋃ i : Fin n, W i.succ, W 0, ?_, ?_, hW 0⟩
  · apply Set.disjoint_left.mpr
    intro x hx h0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero i)) hi h0
  · intro b hb
    refine ⟨fun i => W i.succ, fun i j hij => hd (fun h => hij (Fin.succ_injective _ h)), ?_⟩
    intro i b' hb'
    apply hW i.succ
    intro x hx
    exact (hb' hx).trans (hb (Set.mem_iUnion.mpr ⟨i, hx⟩))

theorem finiteColorLaw_BK_repeated {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    {A : Set (α → Bool)} (hA : IncreasingColors A) (n : ℕ) :
    (finiteColorLaw p).real (repeatedColorOccurrence A n) ≤ (finiteColorLaw p).real A ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ]
    exact ((measureReal_mono (repeatedColorOccurrence_succ_subset A n)).trans
      (finiteColorLaw_BK p (hA.repeatedColorOccurrence n) hA)).trans
        (mul_le_mul_of_nonneg_right ih measureReal_nonneg)

#print axioms measurePreserving_colorPairOr
#print axioms finiteColorLaw_BK
#print axioms finiteColorLaw_BK_repeated

end KiwiLean.R404
