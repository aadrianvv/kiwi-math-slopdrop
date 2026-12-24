import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # The real-frequency exponential Riesz basis hypothesis

The frequency set is countable; the synthesis operator is required to
be a bounded linear isomorphism on the entire square-summable sequence
space, not merely a dense or minimal system. The factor 2π is absorbed
into the frequencies, as in the stationary comparison.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {ι κ : Type*}

/-- Fourier character in angular-frequency coordinates. -/
def rieszWave (t x : E) : ℂ := Complex.exp (↑(inner ℝ t x) * Complex.I)

/-- The standard sequence-space basis vector. -/
def impulse (i : ι) : ℓ²(ι, ℂ) := lp.single 2 i 1

/-- Synthesis on an indexed collection of frequencies. -/
def Synthesizes (T : ℓ²(ι, ℂ) →L[ℂ] Lp ℂ 2 μ) (t : ι → E) : Prop :=
  ∀ i, ⇑(T (impulse i)) =ᵐ[μ] rieszWave (t i)

/-- The exponential Riesz basis property for the measure μ. -/
def HasExponentialBasis (μ : Measure E) : Prop :=
  ∃ Λ : Set E, Λ.Countable ∧ ∃ S : ℓ²(Λ, ℂ) ≃L[ℂ] Lp ℂ 2 μ,
    ∀ i : Λ, ⇑(S (impulse i)) =ᵐ[μ] (fun x => Complex.exp (↑(inner ℝ (i:E) x) * Complex.I))

theorem impulse_injective : Function.Injective (impulse (ι := ι)) := by
  intro i j h
  by_contra hij
  have he := congrArg (fun x : ℓ²(ι, ℂ) => x i) h
  simp only [impulse, lp.single_apply_self, lp.single_apply_ne _ _ _ hij, one_ne_zero] at he

theorem Synthesizes.injective {t : ι → E} {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 μ}
    (h : Synthesizes S.toContinuousLinearMap t) : Function.Injective t := by
  intro i j hij
  apply impulse_injective
  apply S.injective
  apply Lp.ext
  exact (h i).trans (hij.symm ▸ (h j).symm)

namespace Riesz

private theorem two_real_pos : 0 < (2:ℝ≥0∞).toReal := by simp

/-- Coordinate restriction along any injection is a contraction. -/
def pull (f : κ → ι) (hf : Function.Injective f) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  let T : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ) := {
    toFun := fun x => ⟨x ∘ f, memℓp_gen (((lp.memℓp x).summable two_real_pos).comp_injective hf)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  T.mkContinuous 1 fun x => by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le two_real_pos (norm_nonneg _) (fun s => ?_)
    have h := lp.sum_rpow_le_norm_rpow two_real_pos x (s.map ⟨f, hf⟩)
    rw [Finset.sum_map] at h
    exact h

theorem pull_apply (f : κ → ι) (hf : Function.Injective f) (x : ℓ²(ι, ℂ)) (j : κ) :
    pull f hf x j = x (f j) := rfl

theorem pull_impulse (f : κ → ι) (hf : Function.Injective f) (j : κ) :
    pull f hf (impulse (f j)) = impulse j := by
  refine lp.ext (funext fun k => ?_)
  rw [pull_apply]
  by_cases h : k = j
  · subst k
    simp [impulse]
  · rw [impulse, impulse, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ (hf.ne h)]

theorem pull_other (f : κ → ι) (hf : Function.Injective f) (i : ι) (hi : i ∉ range f) :
    pull f hf (impulse i) = 0 := by
  refine lp.ext (funext fun j => ?_)
  rw [pull_apply, impulse, lp.single_apply_ne _ _ _ (show f j ≠ i from fun h => hi ⟨j,h⟩)]
  rfl

def reindex (e : ι ≃ κ) : ℓ²(κ, ℂ) ≃L[ℂ] ℓ²(ι, ℂ) :=
  ContinuousLinearEquiv.ofBijective (pull e e.injective)
    (LinearMap.ker_eq_bot.mpr (by
      intro x y he
      refine lp.ext (funext fun j => ?_)
      obtain ⟨i, rfl⟩ := e.surjective j
      exact congrArg (fun t : ℓ²(ι, ℂ) => t i) he))
    (LinearMap.range_eq_top.mpr (by
      intro x
      refine ⟨pull e.symm e.symm.injective x, lp.ext (funext fun i => ?_)⟩
      change x (e.symm (e i)) = x i
      rw [e.symm_apply_apply]))

/-- Splitting coefficients on a disjoint union. -/
def split : ℓ²(ι ⊕ κ, ℂ) ≃L[ℂ] (ℓ²(ι, ℂ) × ℓ²(κ, ℂ)) :=
  ContinuousLinearEquiv.ofBijective
    ((pull Sum.inl Sum.inl_injective).prod (pull Sum.inr Sum.inr_injective))
    (LinearMap.ker_eq_bot.mpr (by
      intro x y he
      refine lp.ext (funext fun i => ?_)
      cases i with
      | inl j => exact congrArg (fun t : ℓ²(ι, ℂ) × ℓ²(κ, ℂ) => t.1 j) he
      | inr j => exact congrArg (fun t : ℓ²(ι, ℂ) × ℓ²(κ, ℂ) => t.2 j) he))
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨x,y⟩
      refine ⟨⟨Sum.elim x y, ?_⟩, rfl⟩
      exact memℓp_gen (Summable.sum _ ((lp.memℓp x).summable two_real_pos)
        ((lp.memℓp y).summable two_real_pos))))

theorem split_left (i : ι) : split (impulse (Sum.inl i : ι ⊕ κ)) = (impulse i, 0) :=
  Prod.ext (pull_impulse Sum.inl Sum.inl_injective i)
    (pull_other _ Sum.inr_injective _ (by simp))

theorem split_right (j : κ) : split (impulse (Sum.inr j : ι ⊕ κ)) = (0, impulse j) :=
  Prod.ext (pull_other _ Sum.inl_injective _ (by simp))
    (pull_impulse Sum.inr Sum.inr_injective j)

end Riesz

/-- Synthesis indexed by an arbitrary countable type yields an actual
countable set of real frequencies without repetitions. -/
theorem Synthesizes.hasExponentialBasis [Countable ι] {t : ι → E}
    {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 μ}
    (h : Synthesizes S.toContinuousLinearMap t) : HasExponentialBasis μ := by
  let e := Equiv.ofInjective t h.injective
  refine ⟨range t, countable_range t, (Riesz.reindex e).trans S, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change ⇑(S (Riesz.pull e e.injective (impulse (e i)))) =ᵐ[μ] rieszWave (t i)
  rw [Riesz.pull_impulse]
  exact h i

end KiwiLean.R403

