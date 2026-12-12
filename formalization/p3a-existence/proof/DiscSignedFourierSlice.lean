import DiscFourierSeries
import FiniteFourierMomentIndex
import Mathlib.Logic.Equiv.Bool

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

noncomputable def signedSliceFlip (T : Finset ℕ) : (Bool×T)≃(Bool×T) :=
  Equiv.prodCongr Equiv.boolNot (Equiv.refl T)

def signedSliceFrequency (T : Finset ℕ) (u : Bool×T) : ℤ :=
  if u.1 then (u.2.val:ℤ) else -(u.2.val:ℤ)

noncomputable def signedSliceCoeff (T : Finset ℕ) (a : ℕ→ℂ) (u : Bool×T) : ℂ :=
  if u.1 then a u.2.val/2 else conj (a u.2.val)/2

theorem signedSliceFrequency_injective (T : Finset ℕ) (hT : ∀ i ∈ T, 0 < i) :
    Function.Injective (signedSliceFrequency T) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have hi := hT i.val i.property
  have hj := hT j.val j.property
  cases b <;> cases c
  · change -(i.val:ℤ)=-(j.val:ℤ) at h
    exact Prod.ext rfl (Subtype.ext (by change i.val=j.val; omega))
  · change -(i.val:ℤ)=(j.val:ℤ) at h
    omega
  · change (i.val:ℤ)=-(j.val:ℤ) at h
    omega
  · change (i.val:ℤ)=(j.val:ℤ) at h
    exact Prod.ext rfl (Subtype.ext (by change i.val=j.val; omega))

theorem signedSliceFrequency_flip (T : Finset ℕ) (u : Bool×T) :
    signedSliceFrequency T (signedSliceFlip T u)= -signedSliceFrequency T u := by
  obtain ⟨b,i⟩ := u
  cases b <;> simp [signedSliceFlip,Equiv.boolNot,signedSliceFrequency]

theorem signedSliceCoeff_flip (T : Finset ℕ) (a : ℕ→ℂ) (u : Bool×T) :
    signedSliceCoeff T a (signedSliceFlip T u)=star (signedSliceCoeff T a u) := by
  obtain ⟨b,i⟩ := u
  cases b <;> simp [signedSliceFlip,Equiv.boolNot,signedSliceCoeff]

theorem signedSlice_fourierValue (T : Finset ℕ) (a : ℕ→ℂ) (t : AddCircle (1:ℝ)) :
    finiteFourierValue (signedSliceFrequency T) (signedSliceCoeff T a) t =
      ∑ n∈T,fourierPair n (a n) t := by
  unfold finiteFourierValue
  rw [Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib]
  have H (x : T) : signedSliceCoeff T a (true,x)*fourier (signedSliceFrequency T (true,x)) t +
      signedSliceCoeff T a (false,x)*fourier (signedSliceFrequency T (false,x)) t =
      fourierPair x.val (a x.val) t := by
    simp [signedSliceFrequency,signedSliceCoeff,fourierPair,smul_eq_mul]
  simp_rw [H]
  exact Finset.sum_attach T (fun n => fourierPair n (a n) t)

theorem signedSliceCoeff_norm (T : Finset ℕ) (a : ℕ→ℂ) (u : Bool×T) :
    ‖signedSliceCoeff T a u‖=‖a u.2.val‖/2 := by
  obtain ⟨b,i⟩ := u
  cases b <;> simp [signedSliceCoeff]

theorem signedSliceCoeff_square_mass (T : Finset ℕ) (a : ℕ→ℂ) :
    (∑ u : Bool×T,‖signedSliceCoeff T a u‖^2) = (∑ n∈T,‖a n‖^2)/2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib]
  have H (x : T) : ‖signedSliceCoeff T a (true,x)‖^2+‖signedSliceCoeff T a (false,x)‖^2=
      ‖a x.val‖^2/2 := by
    rw [signedSliceCoeff_norm,signedSliceCoeff_norm]
    change (‖a x.val‖/2)^2+(‖a x.val‖/2)^2=_
    ring
  simp_rw [H]
  rw [Finset.sum_div]
  exact Finset.sum_attach T (fun n => ‖a n‖^2/2)

#print axioms signedSlice_fourierValue
end KiwiLean.P3a
