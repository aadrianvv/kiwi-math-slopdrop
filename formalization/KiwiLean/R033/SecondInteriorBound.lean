import KiwiLean.R033.SecondNegativeInterior
import KiwiLean.R033.SecondPositiveExterior

/-! Conditional exclusion of roots away from the initial disk and
the negative terminal edge, for iid coefficients with negative drift. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem secondInteriorTest_of_both {F : FBM (1/2)} {n : ℕ} (even : Even n) {μ J : ℝ} (mp : 0 < μ) :
    secondNegativeInterior F n J ∩ secondPositiveExterior F n μ J ⊆ secondInteriorTest F n μ J := by
  rintro z ⟨neg,pos⟩ rev x lo hi cut
  rcases lt_or_ge x 0 with h|h
  · have g := neg rev |x| lo (cut h)
    rw [abs_of_neg h,neg_neg] at g
    have r := raw_negative_shifted even _ mp g
    cases rev <;> exact r
  rw [abs_of_nonneg h] at lo hi
  exact pos rev x lo hi

theorem second_interior_bound (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {μ L η ε : ℝ} (mp : 0 < μ) (lp : 0 ≤ L) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (secondConditional F W L η n).real (secondInteriorTest F n μ J)ᶜ ≤ ε := by
  filter_upwards [second_negative_bound F ν H W raw ind noise good hg bp I lp hp (half_pos ep),
    second_positive_bound F ν H m0 m2 W raw ind noise mp lp η (half_pos ep)] with J h₁ h₂
  filter_upwards [h₁,h₂] with n a b
  intro even
  have sub := compl_subset_compl.mpr (secondInteriorTest_of_both (F:=F) (J:=J) even mp)
  rw [compl_inter] at sub
  have : IsFiniteMeasure (secondConditional F W L η n) := by unfold secondConditional; infer_instance
  exact (measureReal_mono sub).trans
    ((measureReal_union_le ..).trans ((add_le_add (a even) (b even)).trans_eq (add_halves ε)))

#print axioms second_interior_bound
end KiwiLean.R033
