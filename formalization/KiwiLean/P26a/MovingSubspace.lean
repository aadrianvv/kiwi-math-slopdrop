module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Span.Basic

public section

/-!
# The compressed commutator on the moving degree-two subspace

This is equations (2) and (3) of §2 of the P26a rigidity manuscript.
Here `L t` represents `ℓ*t`, `M z (L t)` represents `z*t`, and the two
multiplication identities below express commutativity on the actual products.
The special relation is `z*y ∈ ℓ*T`.  There is **no** assumption that
the subspace `J = ℓ*T + z*T` is the full degree-two space. Nor is the
commutator shown to vanish on J: it is its pairing with J which vanishes.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.MovingSubspace

variable {K T R : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup R] [Module K R]

/-- Endomorphism commutator, as a bundled linear map. -/
def bracket (A C : Module.End K R) : Module.End K R :=
  A.comp C - C.comp A

@[simp] theorem bracket_apply (A C : Module.End K R) (u : R) :
    bracket A C u = A (C u) - C (A u) := by rfl

omit [AddCommGroup T] [Module K T] in
/-- Symmetry in the first two arguments and antisymmetry in the last two
are incompatible with either nonzero sign when 2 is nonzero. No linearity
of `h` itself is needed. -/
private theorem braid_zero [CharZero K] (h : T → T → T → K)
    (hs : ∀ a b c, h a b c = h b a c)
    (ha : ∀ a b c, h a b c = -h a c b) (a b c : T) : h a b c = 0 := by
  have hn : h a b c = -h a b c := calc
    h a b c = h b a c := hs _ _ _
    _ = -h b c a := ha _ _ _
    _ = -h c b a := congrArg Neg.neg (hs _ _ _)
    _ = h c a b := by rw [ha c b a, neg_neg]
    _ = h a c b := hs _ _ _
    _ = -h a b c := ha _ _ _
  have h2 : (2 : K) * h a b c = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact hn
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Commutators of self-adjoint maps are skew-adjoint for the original
bilinear form, even when it is degenerate. -/
theorem bracket_pairing (B : LinearMap.BilinForm K R) (A C : Module.End K R)
    (hA : ∀ v w, B (A v) w = B v (A w))
    (hC : ∀ v w, B (C v) w = B v (C w)) (v w : R) :
    B (bracket A C v) w = -B v (bracket A C w) := by
  simp only [bracket_apply, map_sub, LinearMap.sub_apply, hA, hC, neg_sub]

/-- The subspace to compress to. -/
@[expose] def moving (L : T →ₗ[K] R) (M : T → Module.End K R) (z : T) : Submodule K R :=
  LinearMap.range L ⊔ LinearMap.range ((M z).comp L)

/-- Equation (2): each commutator with the special multiplier has zero
pairing between *all* pairs in the moving subspace. -/
theorem compressed_commutator [CharZero K]
    (B : LinearMap.BilinForm K R) (symmB : ∀ v w, B v w = B w v)
    (L : T →ₗ[K] R) (M : T → Module.End K R)
    (self : ∀ x v w, B (M x v) w = B v (M x w))
    (exchange : ∀ x t, M x (L t) = M t (L x))
    (exchange₂ : ∀ x t u, M x (M t (L u)) = M t (M x (L u)))
    (y z : T) (special : M y (L z) ∈ LinearMap.range L) (x : T)
    {v w : R} (hv : v ∈ moving L M z) (hw : w ∈ moving L M z) :
    B (bracket (M x) (M y) v) w = 0 := by
  obtain ⟨w₀, hw₀⟩ := special
  have kill (p q t : T) : bracket (M p) (M q) (L t) = 0 := by
    rw [bracket_apply, exchange₂, sub_self]
  let Z : T →ₗ[K] R := (M z).comp L
  have Z_apply (t : T) : Z t = M t (L z) := exchange z t
  have swap (p t : T) : bracket (M p) (M y) (Z t) = bracket (M t) (M y) (Z p) := by
    simp only [Z_apply, bracket_apply]
    have h₁ : M p (M y (M t (L z))) = M t (M y (M p (L z))) := calc
      M p (M y (M t (L z))) = M p (M t (M y (L z))) := congrArg (M p) (exchange₂ y t z)
      _ = M t (M p (M y (L z))) := by rw [← hw₀, exchange₂]
      _ = M t (M y (M p (L z))) := congrArg (M t) (exchange₂ p y z)
    rw [h₁, exchange₂ p t z]
  have skew (p : T) (u r : R) : B (bracket (M p) (M y) u) r =
      -B (bracket (M p) (M y) r) u := by
    rw [bracket_pairing B _ _ (self p) (self y), symmB u]
  have zeroZZ (p t u : T) : B (bracket (M p) (M y) (Z t)) (Z u) = 0 :=
    braid_zero (fun a b c => B (bracket (M a) (M y) (Z b)) (Z c))
      (fun a b c => congrArg (fun r => B r (Z c)) (swap a b))
      (fun a b c => skew a (Z b) (Z c)) p t u
  have zeroZL (t u : T) : B (bracket (M x) (M y) (Z t)) (L u) = 0 := by
    rw [skew, kill]
    simp
  change v ∈ LinearMap.range L ⊔ LinearMap.range Z at hv
  change w ∈ LinearMap.range L ⊔ LinearMap.range Z at hw
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
  simp only [map_add, kill, zero_add, zeroZL, zeroZZ, add_zero]

/-- A compressed commutator against eigenvectors with distinct eigenvalues
cuts out the mixed pairing of the other multiplier. -/
theorem zero_between_eigenvectors (B : LinearMap.BilinForm K R)
    (A Y : Module.End K R) (self : ∀ v w, B (Y v) w = B v (Y w))
    {mu nu : K} (hne : mu ≠ nu) {v w : R} (hv : Y v = mu • v)
    (hw : Y w = nu • w) (h : B (bracket A Y v) w = 0) : B (A v) w = 0 := by
  simpa only [bracket_apply, map_sub, LinearMap.sub_apply, hv, map_smul,
    LinearMap.smul_apply, self, hw, smul_eq_mul, ← sub_mul,
    mul_eq_zero, sub_eq_zero, hne, false_or] using h

/-- Equation (3), directly from the actual multiplication relations. No
semisimplicity is presumed: the conclusion applies to each available
pair of eigenvectors in J. -/
theorem distinct_eigenblocks [CharZero K]
    (B : LinearMap.BilinForm K R) (symmB : ∀ v w, B v w = B w v)
    (L : T →ₗ[K] R) (M : T → Module.End K R)
    (self : ∀ x v w, B (M x v) w = B v (M x w))
    (exchange : ∀ x t, M x (L t) = M t (L x))
    (exchange₂ : ∀ x t u, M x (M t (L u)) = M t (M x (L u)))
    (y z : T) (special : M y (L z) ∈ LinearMap.range L) (x : T)
    {v w : R} (hv : v ∈ moving L M z) (hw : w ∈ moving L M z)
    {mu nu : K} (hne : mu ≠ nu) (hmu : M y v = mu • v)
    (hnu : M y w = nu • w) : B (M x v) w = 0 :=
  zero_between_eigenvectors B (M x) (M y) (self y) hne hmu hnu
    (compressed_commutator B symmB L M self exchange exchange₂ y z special x hv hw)

end KiwiLean.P26a.MovingSubspace
