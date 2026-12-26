import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
/-! # Two real area estimates for the actual finite charts of a spherical density
An injective map on a conull real set cannot expand a positive finite
density by a constant larger than one. Local integrability in a finite
chart and at the reciprocal origin suffices for finiteness of the total
real length; no global analytic classification of a circle map is used. -/
namespace KiwiLean.R405
open Set Filter MeasureTheory Function Topology
noncomputable section

theorem finite_mass_conull_scale {u v ρ:ℝ→ℝ} {a:ℝ} {s:Set ℝ}
    (ms:MeasurableSet s) (full:∀ᵐx:ℝ ∂volume,x∈s)
    (du:∀x∈s,HasDerivWithinAt u (v x) s x) (inj:InjOn u s)
    (nonneg:∀x,0≤ρ x) (integ:Integrable ρ) (mass:0<∫x,ρ x)
    (read:∀x∈s,|v x| *ρ (u x)=a*ρ x):a≤1:=by
  have eq:(∫x in u '' s,ρ x)=a*∫x,ρ x:=by
    rw [integral_image_eq_integral_abs_deriv_smul ms du inj]
    calc (∫x in s,|v x| • ρ (u x))=∫x in s,a*ρ x:=by
          apply setIntegral_congr_fun ms
          intro x hx
          exact read x hx
         _=a*∫x,ρ x:=by rw [Measure.restrict_eq_self_of_ae_mem full,integral_const_mul]
  have bound:(∫x in u '' s,ρ x)≤∫x,ρ x:=setIntegral_le_integral integ (Eventually.of_forall nonneg)
  rw [eq] at bound
  exact (le_of_mul_le_mul_right (by simpa only [one_mul] using bound : a*(∫x,ρ x)≤1*(∫x,ρ x)) mass)

theorem integrable_from_reciprocal {ρ E:ℝ→ℝ}
    (localFinite:∀a b,IntegrableOn ρ (Icc a b))
    (inverseOrigin:∃e:ℝ,0<e ∧ IntegrableOn E (Icc (-e) e))
    (chart:∀x:ℝ,x≠0→ |x|⁻¹^2*ρ x⁻¹=E x):Integrable ρ:=by
  obtain ⟨e,ep,hE⟩:=inverseOrigin
  let S:=Icc (-e) e \ {0}
  have ms:MeasurableSet S:=measurableSet_Icc.diff (measurableSet_singleton _)
  let invR:=fun t:ℝ=>t⁻¹
  have der (t:ℝ) (ht:t∈S):HasDerivWithinAt invR (-(t^2)⁻¹) S t:=by
    exact (hasDerivAt_inv (show t≠0 from ht.2)).hasDerivWithinAt
  have price:IntegrableOn (fun t:ℝ=>|-(t^2)⁻¹| • ρ t⁻¹) S:=by
    apply (hE.mono_set Set.sdiff_subset).congr_fun _ ms
    intro t ht
    simpa only [abs_neg,abs_inv,abs_pow,inv_pow,smul_eq_mul] using (chart t ht.2).symm
  have hi:IntegrableOn ρ (invR '' S):=(integrableOn_image_iff_integrableOn_abs_deriv_smul ms der inv_injective.injOn ρ).mpr price
  have cover:Icc (-e⁻¹) e⁻¹ ∪ invR '' S=univ:=by
    apply eq_univ_of_forall
    intro z
    by_cases hz:z∈Icc (-e⁻¹) e⁻¹
    · exact Or.inl hz
    · right
      have lt:e⁻¹ < abs z:=lt_of_not_ge (fun h=>hz (abs_le.mp h))
      have pos:0 < abs z:=(inv_pos.mpr ep).trans lt
      have i:abs (z⁻¹) ≤ e:=by
        rw [abs_inv]
        calc (abs z)⁻¹ ≤ (e⁻¹)⁻¹:=inv_anti₀ (inv_pos.mpr ep) lt.le
             _=e:=inv_inv _
      exact ⟨z⁻¹,⟨abs_le.mp i,inv_ne_zero (abs_pos.mp pos)⟩,inv_inv z⟩
  have out:IntegrableOn ρ (Icc (-e⁻¹) e⁻¹ ∪ invR '' S):=integrableOn_union.mpr ⟨localFinite _ _,hi⟩
  rwa [cover,integrableOn_univ] at out

#print axioms finite_mass_conull_scale
#print axioms integrable_from_reciprocal
end
end KiwiLean.R405
