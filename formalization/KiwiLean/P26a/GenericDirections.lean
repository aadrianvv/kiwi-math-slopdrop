module

public import KiwiLean.P26a.ExtendDirections
public import Mathlib.Tactic.LinearCombination

public section

/-!
# Coordinate directions on the generic two-form field

We extend the polynomial partial derivatives by the quotient rule.
The two sets of variables index the coordinates of ℓ and z in a fixed
basis. Only the original products and degree tensor have constant entries.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

noncomputable section

namespace Fractions

variable {F A L : Type*} [Field F] [CommRing A] [Nontrivial A] [Algebra F A] [Field L]
  [Algebra A L] [IsFractionRing A L]
variable (L) (D : Derivation F A A)

private theorem represent (A : Type*) [CommRing A] [Nontrivial A] [Algebra A L] [IsFractionRing A L] (x : L) :
    ∃ a b : A, algebraMap A L b ≠ 0 ∧ x * algebraMap A L b = algebraMap A L a := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A x
  have hn : algebraMap A L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a, b, hn, (eq_div_iff hn).mp hab.symm⟩

private theorem quotient_rule :
    ∃ f : L → L, ∀ x (p q : A), x * algebraMap A L q = algebraMap A L p →
      f x * algebraMap A L q + x * algebraMap A L (D q) = algebraMap A L (D p) := by
  let φ := algebraMap A L
  choose a b hb ha using represent L A
  refine ⟨fun x => (φ (D (a x)) - x * φ (D (b x))) / φ (b x), ?_⟩
  intro x p q h
  have cross : a x * q = p * b x := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_mul, ← ha, ← h, mul_right_comm]
  have eq := congrArg (fun t => algebraMap A L (D t)) cross
  simp only [D.leibniz, smul_eq_mul, map_add, map_mul, ← ha, ← h] at eq
  apply mul_right_cancel₀ (hb x)
  dsimp only [φ]
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ (hb x)]
  linear_combination eq

variable [Algebra F L] [IsScalarTower F A L]

theorem exists_extension :
    ∃ d : Derivation F L L, ∀ x, d (algebraMap A L x) = algebraMap A L (D x) := by
  obtain ⟨f, hf⟩ := quotient_rule L D
  have base (x : A) : f (algebraMap A L x) = algebraMap A L (D x) := by
    simpa only [map_one, mul_one, D.map_one_eq_zero, map_zero, mul_zero, add_zero] using
      hf _ x 1 (by rw [map_one, mul_one])
  have add (x y : L) : f (x + y) = f x + f y := by
    obtain ⟨a, b, hb, hx⟩ := represent L A x
    obtain ⟨c, d, hd, hy⟩ := represent L A y
    have h₁ := hf x (a * d) (b * d) (by rw [map_mul, map_mul, ← mul_assoc, hx])
    have h₂ := hf y (c * b) (b * d) (by rw [map_mul, map_mul, mul_comm _ (algebraMap A L d),
      ← mul_assoc, hy])
    have h := hf (x + y) (a * d + c * b) (b * d) (by
      rw [add_mul, map_add, map_mul, map_mul, map_mul, ← mul_assoc, hx,
        mul_comm (algebraMap A L b), ← mul_assoc y, hy])
    rw [map_add, map_add, ← h₁, ← h₂, add_mul x] at h
    apply mul_right_cancel₀ (show algebraMap A L (b * d) ≠ 0 by rw [map_mul]; exact mul_ne_zero hb hd)
    linear_combination h
  have mul (x y : L) : f (x * y) = x * f y + y * f x := by
    obtain ⟨a, b, hb, hx⟩ := represent L A x
    obtain ⟨c, d, hd, hy⟩ := represent L A y
    have h := hf (x * y) (a * c) (b * d) (by rw [map_mul, map_mul, mul_mul_mul_comm, hx, hy])
    have h₁ := hf x a b hx
    have h₂ := hf y c d hy
    simp only [D.leibniz, smul_eq_mul, map_add, map_mul, ← h₁, ← h₂, ← hx, ← hy] at h
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    linear_combination h
  have constants (c : F) : f (algebraMap F L c) = 0 := by
    rw [IsScalarTower.algebraMap_apply F A L, base, D.map_algebraMap, map_zero]
  let g : L →ₗ[F] L :=
    { toFun := f
      map_add' := add
      map_smul' := fun c x => by
        change f (c • x) = c • f x
        rw [Algebra.smul_def, mul, constants, mul_zero, add_zero, Algebra.smul_def] }
  have one : f 1 = 0 := by simpa only [map_one] using constants 1
  exact ⟨⟨g, one, mul⟩, base⟩

@[expose] def extend : Derivation F L L := (exists_extension L D).choose

theorem extend_apply (x : A) :
    extend L D (algebraMap A L x) = algebraMap A L (D x) :=
  (exists_extension L D).choose_spec x

theorem commute (E : Derivation F A A) (h : ∀ a, D (E a) = E (D a)) (x : L) :
    extend L D (extend L E x) = extend L E (extend L D x) := by
  let c := Extension.commutator (extend L D) (extend L E)
  have hc (a : A) : c (algebraMap A L a) = 0 := by
    change extend L D (extend L E (algebraMap A L a)) -
      extend L E (extend L D (algebraMap A L a)) = 0
    rw [extend_apply, extend_apply, extend_apply, extend_apply, h, sub_self]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  apply sub_eq_zero.mp
  change c (algebraMap A L a / algebraMap A L b) = 0
  rw [c.leibniz_div, hc, hc, smul_zero, smul_zero, sub_zero, smul_zero]

end Fractions

namespace Based

open MvPolynomial GradedPencil PencilAdvance

variable {F L R n T : Type*} [Field F] [Field L] [Algebra F L]
    [CommRing R] [Algebra L R] [Fintype n] [Fintype T] [DecidableEq n] [DecidableEq T]
    {P : Pieces L R} [FiniteDimensional L P.R] [FiniteDimensional L P.S]
    (B : Based n T P)

/-- The two generic coefficient tuples, and constancy of the multiplication
table and degree tensor in the original bases. -/
structure Generic (F : Type*) [Field F] [Algebra F L]
    [Algebra (MvPolynomial (T ⊕ T) F) L] (z : P.T) : Prop where
  ell : ∀ i, B.t.equivFun P.ell i = algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inl i))
  atZ : ∀ i, B.t.equivFun z i = algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inr i))
  product : ∀ i j k, ∃ c : F, algebraMap F L c = B.r.repr (mul₁ P (B.t i) (B.t j)) k
  degree : ∀ i j k, ∃ c : F, algebraMap F L c = B.deg (((B.t k : R) * B.r j) * B.r i)

variable [Algebra (MvPolynomial (T ⊕ T) F) L] [IsFractionRing (MvPolynomial (T ⊕ T) F) L]
    [IsScalarTower F (MvPolynomial (T ⊕ T) F) L] {B} {z : P.T} (g : B.Generic F z)

omit [Fintype n] [DecidableEq n] [DecidableEq T]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L] in
include g in
theorem Generic.tensor (d : Derivation F L L) (i j : n) :
    dvec d (B.tensor i j) = 0 := by
  funext k
  obtain ⟨c, hc⟩ := g.degree i j k
  change d (B.deg (((B.t k : R) * B.r j) * B.r i)) = 0
  rw [← hc, d.map_algebraMap]

omit [DecidableEq n] [IsFractionRing (MvPolynomial (T ⊕ T) F) L]
    [IsScalarTower F (MvPolynomial (T ⊕ T) F) L] in
include g in
theorem Generic.times (d : Derivation F L L) (i : T) (k : n) :
    dvec d (B.times i k) = 0 := by
  funext j
  obtain ⟨c, hc⟩ := g.product i j k
  change d (B.times i k j) = 0
  rw [Based.times, LinearMap.toMatrix_apply, ← hc, d.map_algebraMap]

/-- The two families of partial derivatives needed by the pencil. -/
@[expose] def Generic.directions (g : B.Generic F z)
    (y : P.T) (incidence : ∃ w : P.T, (y : R) * z = (P.ell : R) * w) :
    Directions F (B.pencil y z incidence) where
  dl t := Fractions.extend L (pderiv (.inl t : T ⊕ T))
  dz t := Fractions.extend L (pderiv (.inr t : T ⊕ T))
  lell t := by
    funext j
    change Fractions.extend L (pderiv (.inl t : T ⊕ T) (R := F)) (B.t.equivFun P.ell j) =
      B.t.equivFun (B.t t) j
    rw [g.ell, Fractions.extend_apply, pderiv_X, Module.Basis.equivFun_self]
    by_cases h : t = j <;> simp [h, Ne.symm]
  zell t := by
    funext j
    change Fractions.extend L (pderiv (.inr t : T ⊕ T) (R := F)) (B.t.equivFun P.ell j) = 0
    rw [g.ell, Fractions.extend_apply, pderiv_X_of_ne (by simp), map_zero]
  zz t := by
    funext j
    change Fractions.extend L (pderiv (.inr t : T ⊕ T) (R := F)) (B.t.equivFun z j) =
      B.t.equivFun (B.t t) j
    rw [g.atZ, Fractions.extend_apply, pderiv_X, Module.Basis.equivFun_self]
    by_cases h : t = j <;> simp [h, Ne.symm]
  lC _ := g.tensor _
  zC _ := g.tensor _
  lX _ := g.times _
  zX _ := g.times _
  commute a b := Fractions.commute L _ _ (pderiv_comm (.inr a : T ⊕ T) (.inl b))

end Based

#print axioms Fractions.extend
#print axioms Fractions.commute
#print axioms Based.Generic.directions

end
end KiwiLean.P26a.PencilBridge
