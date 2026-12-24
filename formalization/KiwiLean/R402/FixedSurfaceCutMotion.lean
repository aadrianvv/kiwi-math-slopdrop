module

public import KiwiLean.R402.FixedSurfaceLineBound
public import KiwiLean.R402.FixedSurfaceRankDerivative
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# R402 §5: varying a cut proves the product inclusion

The actual degree-l−j multiplication map is deformed by replacing H
with H+sD. Its first two coefficients are multiplication by H^j
and j H^(j−1)D, taken modulo the same space T. Maximum rank implies
the second sends each kernel vector to the image of the first.
After dividing by j, the correction differs from Dv by a multiple
of H, giving the required inclusion in the actual quotient.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceCutMotion

open Finset
open FixedSurfaceCutRanks FixedSurfaceRankDerivative FixedSurfaceLineBound
open scoped BigOperators

noncomputable section

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Multiplication by the j-th power of the varied cut, followed by the
linear quotient by T. The ring of representatives and T remain fixed. -/
def cutFamily {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B)
    (l j : ℕ) (D : B) (s : K) : data.grade ((l : ℤ) - j) →ₗ[K] B ⧸ T :=
  T.mkQ.comp ((mulLinear ((x + s • D) ^ j)).domRestrict _)

/-- Binomial coefficients of the actual varied multiplication map. -/
def cutCoefficient {x : B} (data : HomogeneousCut (K := K) x) (T : Submodule K B)
    (l j : ℕ) (D : B) (m : ℕ) : data.grade ((l : ℤ) - j) →ₗ[K] B ⧸ T :=
  T.mkQ.comp ((mulLinear (D ^ m * x ^ (j - m) * (j.choose m : B))).domRestrict _)

theorem specialize_cutCoefficient {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) (D : B) (s : K) :
    specialize (cutCoefficient data T l j D) j s = cutFamily data T l j D s := by
  ext v
  simp only [specialize, LinearMap.sum_apply, LinearMap.smul_apply, cutFamily, cutCoefficient,
    LinearMap.comp_apply, LinearMap.domRestrict_apply]
  change (∑ m ∈ range (j + 1), s ^ m • T.mkQ (D ^ m * x ^ (j - m) * (j.choose m : B) * v.val)) =
    T.mkQ ((x + s • D) ^ j * v.val)
  rw [add_comm x (s • D), add_pow, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← map_smul]
  congr 1
  simp only [Algebra.smul_def, mul_pow, map_pow, mul_assoc]

@[simp] theorem cutCoefficient_zero {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) (D : B) (v : data.grade ((l : ℤ) - j)) :
    cutCoefficient data T l j D 0 v = T.mkQ (x ^ j * v.val) := by
  change T.mkQ (D ^ (0 : ℕ) * x ^ (j - 0) * (j.choose 0 : B) * v.val) = _
  simp

theorem cutCoefficient_one {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) (D : B) (v : data.grade ((l : ℤ) - (j + 1 : ℕ))) :
    cutCoefficient data T l (j + 1) D 1 v =
      ((j + 1 : ℕ) : K) • T.mkQ (x ^ j * (D * v.val)) := by
  change T.mkQ (D ^ (1 : ℕ) * x ^ (j + 1 - 1) * ((j + 1).choose 1 : B) * v.val) = _
  rw [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, ← map_smul, Algebra.smul_def, map_natCast]
  congr 1
  ac_rfl

/-- The precise multiplication inclusion (D U_{j+1} subset U_j) for an
actual cut of maximal rank. Maximality is only a comparison of the
varied maps modulo T, not any premise about the desired product. -/
theorem cutImage_mul_of_maximal [CharZero K] {x : B}
    (data : HomogeneousCut (K := K) x) (T : Submodule K B) (l j : ℕ) (D : B)
    (direction : ∀ d v, v ∈ data.grade d → D * v ∈ data.grade (d + 1))
    (maximal : ∀ s, Module.finrank K (cutFamily data T l (j + 1) D s).range ≤
      Module.finrank K (cutFamily data T l (j + 1) D 0).range)
    (a : CutAlgebra x) (aIn : a ∈ cutImage data T l (j + 1)) :
    (Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))) D * a ∈ cutImage data T l j := by
  classical
  let _ := data.finite ((l : ℤ) - (j + 1 : ℕ))
  have fromCoeff : ∀ s, Module.finrank K (specialize (cutCoefficient data T l (j + 1) D) (j + 1) s).range ≤
      Module.finrank K (cutCoefficient data T l (j + 1) D 0).range := by
    intro s
    rw [specialize_cutCoefficient, ← specialize_zero (cutCoefficient data T l (j + 1) D) (j + 1),
      specialize_cutCoefficient]
    exact maximal s
  obtain ⟨v, rfl⟩ := aIn
  let vGrade : data.grade ((l : ℤ) - (j + 1 : ℕ)) := ⟨v.val, v.property.1⟩
  have inKer : cutCoefficient data T l (j + 1) D 0 vGrade = 0 := by
    rw [cutCoefficient_zero]
    exact (Submodule.Quotient.mk_eq_zero (p := T)).mpr v.property.2
  obtain ⟨w, wEq⟩ := firstCoefficient_mem_range_of_maximal
    (cutCoefficient data T l (j + 1) D) (j + 1) (by omega) fromCoeff vGrade inKer
  rw [cutCoefficient_zero, cutCoefficient_one] at wEq
  let n : K := ((j + 1 : ℕ) : K)
  have nNe : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast Nat.succ_ne_zero j
  have adjusted : T.mkQ (x ^ j * (D * v.val)) =
      n⁻¹ • T.mkQ (x ^ (j + 1) * w.val) := by
    have eq := congrArg (fun z : B ⧸ T => n⁻¹ • z) wEq
    change n⁻¹ • T.mkQ (x ^ (j + 1) * w.val) =
      n⁻¹ • n • T.mkQ (x ^ j * (D * v.val)) at eq
    rw [smul_smul, inv_mul_cancel₀ nNe, one_smul] at eq
    exact eq.symm
  let lifted : B := D * v.val - x * (n⁻¹ • w.val)
  have degrees : (l : ℤ) - (j + 1 : ℕ) + 1 = (l : ℤ) - j := by omega
  have liftGrade : lifted ∈ data.grade ((l : ℤ) - j) := by
    rw [← degrees]
    exact Submodule.sub_mem _ (direction _ _ v.property.1)
      (data.mul_grade _ _ ((data.grade _).smul_mem n⁻¹ w.property))
  have correction : x ^ j * (x * (n⁻¹ • w.val)) = n⁻¹ • (x ^ (j + 1) * w.val) := by
    rw [mul_smul_comm, mul_smul_comm, pow_succ, mul_assoc]
  have liftIn : x ^ j * lifted ∈ T := by
    apply (Submodule.Quotient.mk_eq_zero (p := T)).mp
    change T.mkQ (x ^ j * (D * v.val - x * (n⁻¹ • w.val))) = 0
    rw [mul_sub, map_sub, correction, map_smul, adjusted, sub_self]
  let q := Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))
  have cutZero : q x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
  refine ⟨⟨lifted, ⟨liftGrade, liftIn⟩⟩, ?_⟩
  change q (D * v.val - x * (n⁻¹ • w.val)) = q D * q v.val
  rw [map_sub, map_mul, map_mul, cutZero, zero_mul, sub_zero]

section Read

variable {A : Type*} [CommRing A] [Algebra K A] [CharZero K]

/-- Once the two chosen directions restrict to coordinates 1 and t, the
actual images satisfy the exact `ExpandsInto` used by the line ladder.
The same argument applies to a plane cut and to each cut inside the plane. -/
theorem readCutImage_expands_of_maximal {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) (read : CutAlgebra x →ₐ[K] A)
    (D0 D1 : B) (t : A)
    (oneDirection : ∀ d v, v ∈ data.grade d → D0 * v ∈ data.grade (d + 1))
    (tDirection : ∀ d v, v ∈ data.grade d → D1 * v ∈ data.grade (d + 1))
    (oneValue : read ((Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))) D0) = 1)
    (tValue : read ((Ideal.Quotient.mkₐ K (Ideal.span ({x} : Set B))) D1) = t)
    (maximalOne : ∀ s, Module.finrank K (cutFamily data T l (j + 1) D0 s).range ≤
      Module.finrank K (cutFamily data T l (j + 1) D0 0).range)
    (maximalT : ∀ s, Module.finrank K (cutFamily data T l (j + 1) D1 s).range ≤
      Module.finrank K (cutFamily data T l (j + 1) D1 0).range) :
    ExpandsInto t ((cutImage data T l (j + 1)).map read.toLinearMap)
      ((cutImage data T l j).map read.toLinearMap) := by
  constructor
  · rintro _ ⟨z, zIn, rfl⟩
    refine ⟨_, cutImage_mul_of_maximal data T l j D0 oneDirection maximalOne z zIn, ?_⟩
    change read ((_ : CutAlgebra x) * z) = read z
    rw [map_mul, oneValue, one_mul]
  · rintro _ ⟨z, zIn, rfl⟩
    refine ⟨_, cutImage_mul_of_maximal data T l j D1 tDirection maximalT z zIn, ?_⟩
    change read ((_ : CutAlgebra x) * z) = t * read z
    rw [map_mul, tValue]

end Read

end

end KiwiLean.R402.FixedSurfaceCutMotion
