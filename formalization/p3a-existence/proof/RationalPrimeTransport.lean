import RationalShearChoice
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
namespace KiwiLean.P3a
open MvPolynomial
open scoped nonZeroDivisors Topology

theorem integer_prime_rational_transport {σ : Type*}
    (P Q : MvPolynomial σ ℤ) (hp : Prime P) (hu : IsUnit (constantCoeff P))
    (hnd : ¬P∣Q) :
    Prime (map (algebraMap ℤ ℚ) P) ∧ ¬map (algebraMap ℤ ℚ) P∣map (algebraMap ℤ ℚ) Q := by
  let R := MvPolynomial σ ℤ
  let S := MvPolynomial σ ℚ
  let M := (ℤ⁰).map (C (σ:=σ))
  let : Algebra R S := algebraMvPolynomial
  let : IsLocalization M S := MvPolynomial.isLocalization ℤ⁰ ℚ
  let I := Ideal.span ({P}:Set R)
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd : Disjoint (M:Set R) I := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,ha,he⟩ := Submonoid.mem_map.mp hx
    have H := Ideal.mem_span_singleton.mp hx'
    rw [←he] at H
    obtain ⟨b,_,hP⟩ := (dvd_C_iff_exists (nonZeroDivisors.ne_zero ha)).mp H
    rw [hP,constantCoeff_C] at hu
    exact hp.not_isUnit (IsUnit.map C hu |> fun h => hP.symm ▸ h)
  let f := algebraMap R S
  have hf : f = map (algebraMap ℤ ℚ) := rfl
  have hi : Ideal.map f I = Ideal.span ({f P}:Set S) := by
    rw [Ideal.map_span,Set.image_singleton]
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint M S I hI hd
  have hunder := IsLocalization.under_map_of_isPrime_disjoint M S hI hd
  rw [hi] at hprime hunder
  have hfp : f P≠0 := by
    rw [hf]
    exact (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ)).ne hp.ne_zero
  have hpf : Prime (f P) := (Ideal.span_singleton_prime hfp).mp hprime
  have hnd' : ¬f P∣f Q := by
    intro hh
    apply hnd
    apply Ideal.mem_span_singleton.mp
    change Q∈I
    rw [←hunder]
    exact Ideal.mem_span_singleton.mpr hh
  exact ⟨hf ▸ hpf,hf ▸ hnd'⟩

theorem rational_prime_open_domain_zero_free {σ : Type*} [Fintype σ]
    (P Q : MvPolynomial (Option σ) ℚ) (hi : Irreducible P) (hnd : ¬P∣Q)
    (U : Set (Option σ→ℂ)) (hU : IsOpen U)
    (hshared : ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℚ ℂ) x P=0 →
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) x Q=0) :
    ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℚ ℂ) x P≠0 := by
  obtain ⟨u,lc,hlc,hP⟩ := exists_rational_shear_constant_leading P hi.ne_zero
  exact rational_shear_zero_free P Q hi hnd u lc hlc hP U hU hshared

#print axioms integer_prime_rational_transport
#print axioms rational_prime_open_domain_zero_free
end KiwiLean.P3a
