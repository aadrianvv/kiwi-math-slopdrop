module

public import KiwiLean.P26a.FaceRigidity
public import Mathlib.Algebra.MvPolynomial.Funext

public section

/-!
# Anisotropy from a single specialization

For a polynomial family of quadratic forms, one anisotropic fiber over
an infinite field suffices for anisotropy over the function field. Clear
denominators and restrict to lines through that fiber. A nonzero
polynomial solution along a line can be divided by the common parameter
until it specializes to a nonzero vector, a contradiction. This also
handles indeterminates occurring only in the vector, such as those of z.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Specialization

variable {n σ F R S L : Type*} [Fintype n] [Field F] [CommRing R] [CommRing S]

@[expose] def quad (A : n → n → R) (v : n → R) : R :=
  ∑ i, ∑ j, A i j * v i * v j

@[expose] def Anisotropic (A : n → n → R) : Prop :=
  ∀ v, quad A v = 0 → v = 0

theorem quad_map (f : R →+* S) (A : n → n → R) (v : n → R) :
    f (quad A v) = quad (fun i j => f (A i j)) (fun i => f (v i)) := by
  simp only [quad, map_sum, map_mul]

theorem quad_mul (a : R) (A : n → n → R) (v : n → R) :
    quad A (fun i => a * v i) = a * a * quad A v := by
  simp only [quad, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

open Polynomial in
private theorem polynomial {A : n → n → Polynomial F}
    (h : Anisotropic (fun i j => evalRingHom 0 (A i j))) :
    Anisotropic A := by
  intro v hv
  funext k
  change v k = 0
  by_contra hn
  generalize he : (v k).natDegree = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have zero := h (fun i => evalRingHom 0 (v i)) (by rw [← quad_map, hv, map_zero])
    have div (i) : X ∣ v i := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact congrFun zero i
    choose w hw using div
    have eq : v = fun i => X * w i := funext hw
    rw [eq, quad_mul] at hv
    have sol := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero X_ne_zero X_ne_zero)
    have ne : w k ≠ 0 := by
      intro hk
      exact hn (by rw [hw k, hk, mul_zero])
    rw [hw k, natDegree_X_mul ne] at he
    exact ih (w k).natDegree (by omega) w sol ne rfl

open MvPolynomial

private noncomputable def line (a b : σ → F) : MvPolynomial σ F →+* Polynomial F :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) +
    Polynomial.X * Polynomial.C (b i - a i))

private theorem start (a b : σ → F) : (Polynomial.evalRingHom 0).comp (line a b) = eval a := by
  apply ringHom_ext
  · intro r; simp [line]
  · intro i; simp [line]

private theorem finish (a b : σ → F) : (Polynomial.evalRingHom 1).comp (line a b) = eval b := by
  apply ringHom_ext
  · intro r; simp [line]
  · intro i; simp [line]

variable [Infinite F] {A : n → n → MvPolynomial σ F}

theorem anisotropic_polynomial (a : σ → F) (h : Anisotropic (fun i j => eval a (A i j))) :
    Anisotropic A := by
  intro v hv
  funext k
  apply MvPolynomial.funext
  intro b
  have base : Anisotropic (fun i j => Polynomial.evalRingHom 0 (line a b (A i j))) := by
    change Anisotropic (fun i j => ((Polynomial.evalRingHom 0).comp (line a b)) (A i j))
    rwa [start]
  have zero := polynomial (A := fun i j => line a b (A i j)) base
    (fun i => line a b (v i)) (by rw [← quad_map, hv, map_zero])
  rw [← finish a b, RingHom.comp_apply]
  have eq : line a b (v k) = 0 := congrFun zero k
  rw [eq, map_zero, Pi.zero_apply, map_zero]

variable [Field L] [Algebra (MvPolynomial σ F) L] [IsFractionRing (MvPolynomial σ F) L]

theorem anisotropic_fraction (a : σ → F) (h : Anisotropic (fun i j => eval a (A i j))) :
    Anisotropic (fun i j => algebraMap (MvPolynomial σ F) L (A i j)) := by
  intro v hv
  let f := algebraMap (MvPolynomial σ F) L
  have inj := IsFractionRing.injective (MvPolynomial σ F) L
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ F)) v
  have ne : f b ≠ 0 := (map_ne_zero_iff f inj).mpr (nonZeroDivisors.ne_zero b.property)
  have ex (i) : ∃ w, f w = f b * v i := by
    rw [← Algebra.smul_def]
    exact hb i
  choose w hw using ex
  have zero : quad A w = 0 := by
    apply inj
    change f (quad A w) = f 0
    rw [quad_map, map_zero]
    simp only [hw, quad_mul, f, hv, mul_zero]
  have eq := anisotropic_polynomial a h w zero
  funext i
  apply mul_left_cancel₀ ne
  rw [← hw, eq, Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero]

#print axioms anisotropic_fraction

end KiwiLean.P26a.Specialization
