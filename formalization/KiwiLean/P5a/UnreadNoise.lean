module

public import KiwiLean.P5a.BandPlan
public import Mathlib.Probability.Independence.Integration

/-!
# Mean of the unread noise in a query schedule

The decision to retain a coordinate may use every other entry of the array.
This suffices for the retained centered sum to have mean zero. For controlling
the loss on failure we also compute the second moment of the total count on
any deterministic finite grid.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

open MeasureTheory ProbabilityTheory Finset Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Grid → Ω → ℕ} {a : ℕ}

/-- Centered first and second moments for a deterministic set of grid points. -/
theorem grid_centered_moments (s : Finset Grid)
    (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l) :
    Integrable (fun ω => ∑ p ∈ s, ((Z p ω : ℝ) - 1)) μ ∧
    (∫ ω, ∑ p ∈ s, ((Z p ω : ℝ) - 1) ∂μ) = 0 ∧
    Integrable (fun ω => (∑ p ∈ s, ((Z p ω : ℝ) - 1)) ^ 2) μ ∧
    (∫ ω, (∑ p ∈ s, ((Z p ω : ℝ) - 1)) ^ 2 ∂μ) = 2 * a * s.card := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  let f : Fin s.card → Grid := fun i => (s.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp s.equivFin.symm.injective
  have he (ω : Ω) : (∑ p ∈ s, ((Z p ω : ℝ) - 1)) =
      bandSum s.card (fun i => Z (f i) ω) := by
    rw [← sum_coe_sort]
    exact (s.equivFin.symm.sum_comp (fun q : s => ((Z q.val ω : ℝ) - 1))).symm
  simp_rw [he]
  obtain ⟨hi, hc⟩ := generation_band_centered _ (hz.precomp hf) (fun _ => hm _) (fun _ => hl _)
  exact ⟨hi, hc, generation_band_second _ (hz.precomp hf) (fun _ => hm _) (fun _ => hl _)⟩

/-- The second moment of the uncentered number of descendants. -/
theorem grid_sum_second (s : Finset Grid)
    (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l) :
    Integrable (fun ω => (∑ p ∈ s, (Z p ω : ℝ)) ^ 2) μ ∧
      (∫ ω, (∑ p ∈ s, (Z p ω : ℝ)) ^ 2 ∂μ) = (s.card : ℝ) ^ 2 + 2 * a * s.card := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  let X := fun ω => ∑ p ∈ s, ((Z p ω : ℝ) - 1)
  have he (ω : Ω) : (∑ p ∈ s, (Z p ω : ℝ)) ^ 2 =
      X ω ^ 2 + (2 * s.card : ℝ) * X ω + (s.card : ℝ) ^ 2 := by
    unfold X
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  obtain ⟨hi, hc, hi₂, hc₂⟩ := grid_centered_moments s hz hm hl
  have hi' := hi.const_mul (2 * s.card : ℝ)
  simp_rw [he]
  refine ⟨(hi₂.add hi').add (integrable_const _), ?_⟩
  have hsum : Integrable (fun ω => X ω ^ 2 + (2 * s.card : ℝ) * X ω) μ := hi₂.add hi'
  rw [integral_add hsum (integrable_const _)]
  unfold X
  rw [integral_add hi₂ hi',
    integral_const_mul, integral_const, probReal_univ, one_smul, hc, hc₂]
  ring

/-- A measurable retention rule that ignores the value at `p` is independent
of that value. Replace the ignored coordinate by a fixed zero. -/
theorem unread_independent (p : Grid) (keep : (Grid → ℕ) → Prop)
    (hz : iIndepFun Z μ) (hm : ∀ q, Measurable (Z q))
    (hk : MeasurableSet {x | keep x})
    (hu : ∀ x y, (∀ q, q ≠ p → x q = y q) → (keep x ↔ keep y)) :
    IndepFun (fun ω => if keep (array Z ω) then (1 : ℝ) else 0)
      (fun ω => (Z p ω : ℝ) - 1) μ := by
  let T : Set Grid := {p}
  let S := Tᶜ
  let pad (x : S → ℕ) (q : Grid) := if h : q ∈ S then x ⟨q,h⟩ else 0
  have hp : Measurable pad := by
    apply Measurable.of_eval
    intro q
    by_cases h : q ∈ S
    · simpa [pad,h] using (measurable_pi_apply (X := fun _ : S => ℕ) (⟨q,h⟩ : S))
    · simp [pad,h]
  let g := fun x => if keep x then (1 : ℝ) else 0
  have hg : Measurable g := Measurable.ite hk measurable_const measurable_const
  let read := fun x : T → ℕ => (x ⟨p, rfl⟩ : ℝ) - 1
  have hr : Measurable read :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ) - 1)).comp (measurable_pi_apply _)
  have hind := (hz.indepFun_set S T disjoint_compl_left hm).comp (hg.comp hp) hr
  have he : (g ∘ pad) ∘ (fun ω (i : S) => Z i ω) = fun ω => g (array Z ω) := by
    funext ω
    have hiff := hu (pad (fun i : S => Z i ω)) (array Z ω) (by
      intro q hq
      simp [pad, show q ∈ S from hq, array])
    simp only [Function.comp_apply, g, hiff]
  rw [he] at hind
  exact hind

private theorem unread_term (p : Grid) (keep : (Grid → ℕ) → Prop)
    (hz : iIndepFun Z μ) (hm : ∀ q, Measurable (Z q))
    (hl : ∀ q l, μ.real {ω | Z q ω = l} = generationMass a l)
    (hk : MeasurableSet {x | keep x})
    (hu : ∀ x y, (∀ q, q ≠ p → x q = y q) → (keep x ↔ keep y)) :
    Integrable (fun ω => if keep (array Z ω) then (Z p ω : ℝ) - 1 else 0) μ ∧
      (∫ ω, if keep (array Z ω) then (Z p ω : ℝ) - 1 else 0 ∂μ) = 0 := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  have hind := unread_independent p keep hz hm hk hu
  have hA : MeasurableSet {ω | keep (array Z ω)} :=
    hk.preimage (show Measurable (array Z) from Measurable.of_eval hm)
  have hI : Integrable (fun ω => if keep (array Z ω) then (1 : ℝ) else 0) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (Measurable.ite hA measurable_const measurable_const).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by split <;> simp
  obtain ⟨hy, hc, _⟩ := grid_centered_moments {p} hz hm hl
  simp only [sum_singleton] at hy hc
  have hi := hind.integrable_mul hI hy
  have he := hind.integral_mul_eq_mul_integral hI.aestronglyMeasurable hy.aestronglyMeasurable
  rw [hc, mul_zero] at he
  constructor
  · exact hi.congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply, ite_mul, one_mul, zero_mul])
  · simpa only [Pi.mul_apply, ite_mul, one_mul, zero_mul] using he

/-- The retained sum has mean zero even for dependent decisions. Each
decision is required to ignore only its own coordinate. -/
theorem unread_noise (s : Finset Grid) (keep : Grid → (Grid → ℕ) → Prop)
    (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p l, μ.real {ω | Z p ω = l} = generationMass a l)
    (hk : ∀ p ∈ s, MeasurableSet {x | keep p x})
    (hu : ∀ p ∈ s, ∀ x y, (∀ q, q ≠ p → x q = y q) → (keep p x ↔ keep p y)) :
    Integrable (fun ω => ∑ p ∈ s, if keep p (array Z ω) then (Z p ω : ℝ) - 1 else 0) μ ∧
      (∫ ω, ∑ p ∈ s, if keep p (array Z ω) then (Z p ω : ℝ) - 1 else 0 ∂μ) = 0 := by
  have h (p : Grid) (hp : p ∈ s) := unread_term p (keep p) hz hm hl (hk p hp) (hu p hp)
  refine ⟨integrable_finsetSum s (fun p hp => (h p hp).1), ?_⟩
  rw [integral_finsetSum s (fun p hp => (h p hp).1)]
  exact sum_eq_zero fun p hp => (h p hp).2

end KiwiLean.P5a.Query
