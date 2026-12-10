import KiwiLean.Wave3_7RationalGraft
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A lattice-preserving orientation that places every standard corner
ray strictly inside a prescribed cone of recession directions. -/
namespace KiwiLean.Wave3_7
open Finset

section Transvections
variable {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]

private def transvectionMap (f : E →ₗ[K] K) (w : E) (m : K) : E →ₗ[K] E :=
  LinearMap.id + m • f.smulRight w

private theorem transvectionMap_apply (f : E →ₗ[K] K) (w x : E) (m : K) :
    transvectionMap f w m x = x + (m * f x) • w := by
  simp [transvectionMap,LinearMap.smulRight_apply,smul_smul]

private theorem transvection_inverse (f : E →ₗ[K] K) (w : E) (m : K) (hw : f w = 0) :
    (transvectionMap f w m).comp (transvectionMap f w (-m)) = LinearMap.id := by
  ext x
  simp only [LinearMap.comp_apply,LinearMap.id_apply,transvectionMap_apply]
  have he : f (x + (-m * f x) • w) = f x := by simp [hw]
  rw [he,neg_mul,neg_smul,add_assoc,neg_add_cancel,add_zero]

private def transvection (f : E →ₗ[K] K) (w : E) (m : K) (hw : f w = 0) : E ≃ₗ[K] E :=
  LinearEquiv.ofLinearMap _ _ (transvection_inverse f w m hw) (by
    simpa only [neg_neg] using transvection_inverse f w (-m) hw)

private theorem transvection_apply (f : E →ₗ[K] K) (w x : E) (m : K) (hw : f w = 0) :
    transvection f w m hw x = x+(m*f x) • w :=
  transvectionMap_apply f w x m

end Transvections

section Fit
variable {I J : Type*} [Fintype J] [DecidableEq J]

private def offCoordinateSum (K : Type*) [CommRing K] (a : J) : (J → K) →ₗ[K] K where
  toFun x := ∑ j ∈ univ.erase a, x j
  map_add' _ _ := by simp [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]

private def stdUnit (K : Type*) [CommRing K] (a : J) : J → K := Pi.single a 1

private def intPoint (K : Type*) [CommRing K] (z : J → ℤ) : J → K :=
  fun i => z i

private def orientation (K : Type*) [CommRing K] (u : J → ℤ) (a : J) (hu : u a = 1) (N : ℕ) :
    (J → K) ≃ₗ[K] (J → K) :=
  let e := stdUnit K a
  let A := transvection (LinearMap.proj a) (intPoint K u-e) 1 (by
    simp [e,stdUnit,intPoint,hu])
  let B := transvection (offCoordinateSum K a) e (N : K) (by
    simp [offCoordinateSum,e,stdUnit,Pi.single_apply,Finset.sum_ite_eq'])
  B.trans A

private theorem orientation_apply (K : Type*) [CommRing K] (u : J → ℤ) (a : J)
    (hu : u a = 1) (N : ℕ) (x : J → K) (j : J) :
    orientation K u a hu N x j =
      x j + (N : K)*(∑ i ∈ univ.erase a, x i)*(stdUnit K a j) +
      (x a+(N : K)*(∑ i ∈ univ.erase a, x i)) * ((u j : K)-stdUnit K a j) := by
  simp [orientation,transvection_apply,offCoordinateSum,intPoint,stdUnit]

private theorem orientation_natural {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (u : J → ℤ) (a : J) (hu : u a = 1) (N : ℕ) (x : J → K) :
    orientation L u a hu N (fun j => f (x j)) = fun j => f (orientation K u a hu N x j) := by
  funext j
  rw [orientation_apply,orientation_apply]
  by_cases hj : j=a <;> simp [stdUnit,map_sum,hj]

private theorem orientation_unit (u : J → ℤ) (a j : J) (hu : u a = 1) (N : ℕ) :
    orientation ℝ u a hu N (Pi.single j 1) =
      if j=a then castPoint u else Pi.single j 1+(N : ℝ) • castPoint u := by
  funext l
  rw [orientation_apply]
  by_cases hj : j=a
  · subst j
    simp [stdUnit,castPoint,Pi.single_apply,Finset.sum_ite_eq']
  · simp [hj,stdUnit,castPoint,Pi.single_apply,Finset.sum_ite_eq']
    by_cases hl : l=a
    · simp [hl]
      ring
    · simp [hl]

/-- A lattice automorphism and its scalar extensions over the rationals
and reals. The compatibility equations allow exact lattice counts and
rational vertex presentations to be transported through the map. -/
structure LatticeLinearEquiv (J : Type*) where
  integer : (J → ℤ) ≃ₗ[ℤ] (J → ℤ)
  rational : (J → ℚ) ≃ₗ[ℚ] (J → ℚ)
  real : (J → ℝ) ≃ₗ[ℝ] (J → ℝ)
  int_cast : ∀ z, real (castPoint z) = castPoint (integer z)
  rat_cast : ∀ q, real (rationalPoint q) = rationalPoint (rational q)

/-- If a common strict direction has a unit coordinate, all the rays
of an orthant can be sent strictly into the opening cone by a lattice
automorphism. The basis columns are (u) and (e_j+Nu). -/
theorem exists_strict_lattice_orientation [Fintype I] (forms : I → (J → ℝ) →ₗ[ℝ] ℝ)
    (u : J → ℤ) (a : J) (hu : u a = 1) (hstrict : ∀ i, forms i (castPoint u) < 0) :
    ∃ L : LatticeLinearEquiv J, ∀ i j, forms i (L.real (Pi.single j 1)) < 0 := by
  classical
  have hb (t : I × J) :
      ∃ n : ℕ, forms t.1 (Pi.single t.2 1) / (-forms t.1 (castPoint u)) < (n : ℝ) :=
    exists_nat_gt _
  choose N hN using hb
  let B := ∑ t : I × J, N t
  refine ⟨{
    integer := orientation ℤ u a hu B
    rational := orientation ℚ u a hu B
    real := orientation ℝ u a hu B
    int_cast := fun z => orientation_natural (Int.castRingHom ℝ) u a hu B z
    rat_cast := fun q => orientation_natural (Rat.castHom ℝ) u a hu B q },?_⟩
  intro i j
  change forms i (orientation ℝ u a hu B (Pi.single j 1)) < 0
  rw [orientation_unit]
  by_cases hj : j=a
  · simpa [hj] using hstrict i
  · rw [ite_eq_right hj,map_add,map_smul,smul_eq_mul]
    have hn : N (i,j) ≤ B := single_le_sum (fun t _ => Nat.zero_le _) (mem_univ (i,j))
    have ht := (hN (i,j)).trans_le (Nat.cast_le.mpr hn)
    have h := (div_lt_iff₀ (neg_pos.mpr (hstrict i))).mp ht
    linarith only [h]

#print axioms exists_strict_lattice_orientation
end Fit
section Placement
open Set
variable {J : Type*}

private theorem castPoint_add (x y : J → ℤ) : castPoint (x+y) = castPoint x + castPoint y := by
  ext j
  simp [castPoint]

private theorem castPoint_nsmul (k : ℕ) (x : J → ℤ) : castPoint (k • x) = (k : ℝ) • castPoint x := by
  ext j
  simp [castPoint]

private theorem rationalPoint_add (x y : J → ℚ) :
    rationalPoint (x+y) = rationalPoint x + rationalPoint y := by
  ext j
  simp [rationalPoint]

private theorem LatticeLinearEquiv.int_cast_inv (L : LatticeLinearEquiv J) (z : J → ℤ) :
    L.real.symm (castPoint z) = castPoint (L.integer.symm z) := by
  apply L.real.injective
  rw [LinearEquiv.apply_symm_apply,L.int_cast,LinearEquiv.apply_symm_apply]

private theorem LatticeLinearEquiv.rat_cast_inv (L : LatticeLinearEquiv J) (q : J → ℚ) :
    L.real.symm (rationalPoint q) = rationalPoint (L.rational.symm q) := by
  apply L.real.injective
  rw [LinearEquiv.apply_symm_apply,L.rat_cast,LinearEquiv.apply_symm_apply]

/-- Orient the cap by the inverse of the ray map and translate it by
a lattice vector. -/
def LatticeLinearEquiv.place (L : LatticeLinearEquiv J) (t : J → ℤ) :
    (J → ℝ) ≃ᵃ[ℝ] (J → ℝ) :=
  L.real.symm.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (J → ℝ) (castPoint t))

theorem LatticeLinearEquiv.place_apply (L : LatticeLinearEquiv J) (t : J → ℤ) (x : J → ℝ) :
    L.place t x = castPoint t + L.real.symm x := rfl

theorem LatticeLinearEquiv.place_symm_apply (L : LatticeLinearEquiv J) (t : J → ℤ) (x : J → ℝ) :
    (L.place t).symm x = L.real (x - castPoint t) := by
  apply (L.place t).injective
  rw [AffineEquiv.apply_symm_apply,L.place_apply,LinearEquiv.symm_apply_apply]
  abel

private theorem LatticeLinearEquiv.place_int (L : LatticeLinearEquiv J) (t z : J → ℤ) :
    L.place t (castPoint z) = castPoint (t+L.integer.symm z) := by
  rw [L.place_apply,castPoint_add,L.int_cast_inv]

private theorem LatticeLinearEquiv.place_rat (L : LatticeLinearEquiv J) (t : J → ℤ) (q : J → ℚ) :
    L.place t (rationalPoint q) = rationalPoint ((fun j => (t j : ℚ))+L.rational.symm q) := by
  rw [L.place_apply,rationalPoint_add,L.rat_cast_inv]
  congr 1

theorem LatticeLinearEquiv.place_integral (L : LatticeLinearEquiv J) (t : J → ℤ)
    {P : Set (J → ℝ)} (hP : IsIntegralPolytope P) :
    IsIntegralPolytope (L.place t '' P) := by
  classical
  obtain ⟨V,rfl⟩ := hP
  let g (z : J → ℤ) := t + L.integer.symm z
  refine ⟨V.image g,?_⟩
  change (L.place t).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull,Set.image_image,Finset.coe_image,Set.image_image]
  simp only [AffineEquiv.coe_toAffineMap,L.place_int,g]

theorem LatticeLinearEquiv.place_rational (L : LatticeLinearEquiv J) (t : J → ℤ)
    {P : Set (J → ℝ)} (hP : IsRationalPolytope P) :
    IsRationalPolytope (L.place t '' P) := by
  classical
  obtain ⟨V,rfl⟩ := hP
  let g (q : J → ℚ) := (fun j => (t j : ℚ)) + L.rational.symm q
  refine ⟨V.image g,?_⟩
  change (L.place t).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull,Set.image_image,Finset.coe_image,Set.image_image]
  simp only [AffineEquiv.coe_toAffineMap,L.place_rat,g]

/-- The placed cap has the identical lattice count at each positive dilation. -/
def LatticeLinearEquiv.place_lattice_equiv (L : LatticeLinearEquiv J) (t : J → ℤ)
    (P : Set (J → ℝ)) {k : ℕ} (hk : 0 < k) :
    dilatedLattice k P ≃ dilatedLattice k (L.place t '' P) := by
  let e := L.integer.symm.toEquiv.trans (Equiv.addLeft (k • t))
  apply e.subtypeEquiv
  intro z
  change (k : ℝ)⁻¹ • castPoint z ∈ P ↔ (k : ℝ)⁻¹ • castPoint (e z) ∈ L.place t '' P
  have he : (k : ℝ)⁻¹ • castPoint (e z) = L.place t ((k : ℝ)⁻¹ • castPoint z) := by
    change (k : ℝ)⁻¹ • castPoint (k • t + L.integer.symm z) = _
    rw [castPoint_add,castPoint_nsmul,← L.int_cast_inv,L.place_apply,smul_add,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),one_smul,map_smul]
  rw [he]
  exact ⟨fun hz => ⟨_,hz,rfl⟩,fun ⟨w,hw,heq⟩ => (L.place t).injective heq ▸ hw⟩

theorem LatticeLinearEquiv.place_count (L : LatticeLinearEquiv J) (t : J → ℤ)
    (P : Set (J → ℝ)) {k : ℕ} (hk : 0 < k) :
    (dilatedLattice k (L.place t '' P)).ncard = (dilatedLattice k P).ncard :=
  (Nat.card_congr (L.place_lattice_equiv t P hk)).symm

/-- After applying the orientation, a finite rational vertex presentation
can be translated entirely into the nonnegative orthant by a lattice vector. -/
theorem LatticeLinearEquiv.exists_place_nonnegative [Fintype J] (L : LatticeLinearEquiv J)
    {P : Set (J → ℝ)} (hP : IsRationalPolytope P) :
    ∃ t : J → ℤ, L.place t '' P ⊆ {x | ∀ j, 0 ≤ x j} := by
  classical
  obtain ⟨V,rfl⟩ := hP
  have bounds (p : V × J) : ∃ n : ℕ, -(L.real.symm (rationalPoint p.1.val) p.2) < (n : ℝ) :=
    exists_nat_gt _
  choose N hN using bounds
  let B := ∑ p : V × J, N p
  let t (_ : J) : ℤ := B
  refine ⟨t,?_⟩
  change (L.place t).toAffineMap '' _ ⊆ _
  rw [AffineMap.image_convexHull]
  have hconv : Convex ℝ {x : J → ℝ | ∀ j, 0 ≤ x j} := by
    intro x hx y hy a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  apply convexHull_min _ hconv
  rintro x ⟨y,⟨q,hq,rfl⟩,rfl⟩ j
  change 0 ≤ L.place t (rationalPoint q) j
  rw [L.place_apply]
  let p : V × J := (⟨q,hq⟩,j)
  have hb : (N p : ℝ) ≤ (B : ℝ) :=
    Nat.cast_le.mpr (single_le_sum (fun p _ => Nat.zero_le _) (mem_univ p))
  have ht : -(L.real.symm (rationalPoint q) j) < (B : ℝ) := (hN p).trans_le hb
  simp only [castPoint,Pi.add_apply,t,Int.cast_natCast]
  linarith only [ht]

#print axioms LatticeLinearEquiv.place_integral
#print axioms LatticeLinearEquiv.place_rational
#print axioms LatticeLinearEquiv.place_count
#print axioms LatticeLinearEquiv.exists_place_nonnegative
end Placement

end KiwiLean.Wave3_7
