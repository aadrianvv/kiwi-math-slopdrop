import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub
/-! Uniqueness from actual overlap of resampled endpoint laws. Taking
the greatest common submeasure avoids the completed-tail-sigma-field
argument: its mass cannot decrease under a Markov step, hence both
mutually singular residual measures are fixed by every step as well.
This lemma still requires the physical kernel invariance and overlap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory

theorem markov_mass_monotone {X:Type*} [MeasurableSpace X] (K:Kernel X X) {μ ν:Measure X}(h:μ≤ν):
    K ∘ₘ μ ≤ K ∘ₘ ν:=by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs K.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem markov_preserves_total {X:Type*} [MeasurableSpace X] (K:Kernel X X) [IsMarkovKernel K] (μ:Measure X):
    (K ∘ₘ μ) univ=μ univ:=by
  rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
  simp

theorem common_stationary_part {X:Type*} [MeasurableSpace X] (K:Kernel X X) [IsMarkovKernel K]
    (μ ν:Measure X)[IsFiniteMeasure μ][IsFiniteMeasure ν](u:K ∘ₘ μ=μ)(v:K ∘ₘ ν=ν):
    K ∘ₘ (μ⊓ν)=μ⊓ν:=by
  let Z:=μ⊓ν
  have zl:Z≤μ:=inf_le_left
  have zr:Z≤ν:=inf_le_right
  let _ : IsFiniteMeasure Z:=isFiniteMeasure_of_le μ zl
  change K ∘ₘ Z=Z
  apply Measure.eq_of_le_of_measure_univ_eq _ (markov_preserves_total K Z)
  exact le_inf ((markov_mass_monotone K zl).trans_eq u) ((markov_mass_monotone K zr).trans_eq v)

theorem stationary_remainder {X:Type*} [MeasurableSpace X] (K:Kernel X X) (μ Z:Measure X)
    [IsFiniteMeasure Z](l:Z≤μ)(u:K ∘ₘ μ=μ)(v:K ∘ₘ Z=Z):
    K ∘ₘ (μ-Z)=μ-Z:=by
  apply (Measure.add_left_inj Z _ _).mp
  calc (K ∘ₘ (μ-Z))+Z=(K ∘ₘ (μ-Z))+(K ∘ₘ Z):=by rw [v]
       _ = K ∘ₘ ((μ-Z)+Z):=Measure.comp_add.symm
       _ = μ:=by rw [Measure.sub_add_cancel_of_le l,u]
       _ = (μ-Z)+Z:=(Measure.sub_add_cancel_of_le l).symm

set_option maxHeartbeats 140000 in
theorem dlr_dominated_overlap_unique {ι X:Type*} [MeasurableSpace X] (K:ι→Kernel X X)
    [∀i,IsMarkovKernel (K i)] (μ ν:Measure X)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (u:∀i,K i ∘ₘ μ=μ)(v:∀i,K i ∘ₘ ν=ν)
    (overlap:∀(σ τ:Measure X),σ≤μ→τ≤ν→σ≠0→τ≠0→(∀i,K i ∘ₘ σ=σ)→(∀i,K i ∘ₘ τ=τ)→¬σ ⟂ₘ τ):μ=ν:=by
  let Z:=μ⊓ν
  have zl:Z≤μ:=inf_le_left
  have zr:Z≤ν:=inf_le_right
  let _ : IsFiniteMeasure Z:=isFiniteMeasure_of_le μ zl
  have z(i:ι):K i ∘ₘ Z=Z:=common_stationary_part _ μ ν (u i) (v i)
  by_cases L:μ-Z=0
  · have E:Z=μ:=by simpa only [L,zero_add] using Measure.sub_add_cancel_of_le zl
    exact Measure.eq_of_le_of_measure_univ_eq (E ▸ zr) (by simp)
  by_cases R:ν-Z=0
  · have E:Z=ν:=by simpa only [R,zero_add] using Measure.sub_add_cancel_of_le zr
    exact (Measure.eq_of_le_of_measure_univ_eq (E ▸ zl) (by simp)).symm
  have singular:(μ-Z) ⟂ₘ (ν-Z):=by
    apply Measure.mutuallySingular_of_disjoint
    intro W left right
    have l:W+Z≤(μ-Z)+Z:=add_le_add (show W≤μ-Z from left) (le_refl Z)
    have r:W+Z≤(ν-Z)+Z:=add_le_add (show W≤ν-Z from right) (le_refl Z)
    rw [Measure.sub_add_cancel_of_le zl] at l
    rw [Measure.sub_add_cancel_of_le zr] at r
    have H:W+Z≤Z:=le_inf l r
    have H':Z+W≤Z+(0:Measure X):=by rw [add_zero,add_comm Z W];exact H
    exact Measure.le_of_add_le_add_left H'
  exact False.elim (overlap _ _ Measure.sub_le Measure.sub_le L R
     (fun i=>stationary_remainder _ μ Z zl (u i) (z i))
     (fun i=>stationary_remainder _ ν Z zr (v i) (z i)) singular)
#print axioms dlr_dominated_overlap_unique
end KiwiLean.R033
