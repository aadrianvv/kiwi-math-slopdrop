module

public import KiwiLean.P26a.RealizeSpectrum

public section

/-!
# Descent of the two-form assertion for graded pieces

We deduce injectivity in degree one from the second prolongation, and
invariance of the moving space from the incidence relation via the same
coordinate derivations used to differentiate the spectral projections.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

open PencilAdvance GradedPencil

variable {F K n T : Type*} [Field F] [Field K] [Algebra F K] [Fintype n] [Fintype T]
  (A : Pencil K n T)

/-- A vector in the kernel of L annihilates every basis vector. The
constant family with that value is a prolongation, so it is scalar.
A nonzero scalar would force every product to vanish. -/
theorem Pencil.injective [Nonempty n]
    (second : ∀ b : T → T → K, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • A.basis a) : Function.Injective A.L := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  have kill (t : T) : (A.X t).mulVecLin a = 0 := by
    rw [A.product, A.exchange, LinearMap.mem_ker.mp ha, map_zero]
  obtain ⟨c, hc⟩ := second (fun _ => a) fun x t => (kill x).trans (kill t).symm
  by_cases h : c = 0
  · funext i
    rw [hc i, h, zero_smul]
  · have zero : (⊤ : Submodule K (n → K)) ≤ ⊥ := by
      rw [← A.generated, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have eq := kill i
      rw [hc j, map_smul] at eq
      exact (smul_eq_zero.mp eq).resolve_left h
    exact (one_ne_zero (show (1 : n → K) = 0 from zero Submodule.mem_top)).elim

omit [Fintype n] in
private theorem dvec_add (d : Derivation F K K) (a b : n → K) :
    dvec d (a + b) = dvec d a + dvec d b := by
  funext i
  exact map_add d (a i) (b i)

omit [Fintype n] in
private theorem dvec_smul (d : Derivation F K K) (c : K) (a : n → K) :
    dvec d (c • a) = c • dvec d a + d c • a := by
  funext i
  change d (c * a i) = c * d (a i) + d c * a i
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (a i)]

/-- Expand x in the spanning family and differentiate its coefficients.
There is no need to identify the resulting u with a coordinate derivative. -/
theorem Pencil.dTimes (d : Derivation F K K) (fixed : ∀ t i, dvec d (A.X t i) = 0)
    (x t : T → K) :
    ∃ u, dvec d ((A.M t).mulVecLin (A.L x)) =
      (A.M t).mulVecLin (A.L u) + (A.M (dvec d t)).mulVecLin (A.L x) := by
  have hx : x ∈ Submodule.span K (Set.range A.basis) := by
    rw [A.spanning]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, zero_add]
    exact A.dProduct d fixed i t
  | zero =>
    refine ⟨0, ?_⟩
    simp [dvec, funext_iff]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, ?_⟩
    simp only [map_add, dvec_add, hu, hv]
    ac_rfl
  | smul c x _ hx =>
    obtain ⟨u, hu⟩ := hx
    refine ⟨c • u + d c • x, ?_⟩
    simp only [map_smul, dvec_smul, hu, smul_add, map_add]
    rw [add_right_comm]

variable {A} (D : Directions F A)

private theorem differentiated (w : T → K)
    (hw : A.L w = (A.M A.y).mulVecLin (A.L A.z))
    (d : Derivation F K K) (fixed : ∀ t i, dvec d (A.X t i) = 0) :
    (A.M A.y).mulVecLin (A.L (dvec d A.z)) -
      (A.M w).mulVecLin (A.L (dvec d A.ell)) ∈ A.J := by
  obtain ⟨u, hu⟩ := A.dTimes d fixed A.y A.z
  obtain ⟨v, hv⟩ := A.dTimes d fixed w A.ell
  rw [A.exchange, ← hw, A.exchange (dvec d A.z)] at hu
  rw [A.unit, A.unit, A.exchange (dvec d A.ell)] at hv
  rw [hv] at hu
  have h₁ : A.L v ∈ A.J := Submodule.mem_sup_left ⟨v, rfl⟩
  have h₂ : (A.M A.z).mulVecLin (A.L u) ∈ A.J := Submodule.mem_sup_right ⟨u, rfl⟩
  convert A.J.sub_mem h₁ h₂ using 1
  rw [sub_eq_sub_iff_add_eq_add, add_comm]
  exact hu.symm

include D in
theorem Directions.invariant (a : n → K) (ha : a ∈ A.J) :
    (A.M A.y).mulVecLin a ∈ A.J := by
  obtain ⟨w, hw⟩ := A.special
  have liftTest (x : T → K) (h : ∀ i, (A.M x).mulVecLin (A.lt i) ∈ A.J)
      (t : T → K) : (A.M x).mulVecLin (A.L t) ∈ A.J := by
    have ht : t ∈ Submodule.span K (Set.range A.basis) := by
      rw [A.spanning]
      exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact h i
    | zero => rw [map_zero, map_zero]; exact A.J.zero_mem
    | add x y _ _ hx hy => rw [map_add, map_add]; exact A.J.add_mem hx hy
    | smul c x _ hx => rw [map_smul, map_smul]; exact A.J.smul_mem c hx
  have hy : ∀ t, (A.M A.y).mulVecLin (A.L t) ∈ A.J := by
    apply liftTest
    intro i
    have h := differentiated w hw _ (D.zX i)
    rw [D.zz, D.zell, map_zero, map_zero, sub_zero] at h
    exact h
  have hW : ∀ t, (A.M w).mulVecLin (A.L t) ∈ A.J := by
    apply liftTest
    intro i
    have h := differentiated w hw _ (D.lX i)
    rw [D.lell] at h
    simpa only [sub_sub_cancel] using A.J.sub_mem (hy (dvec (D.dl i) A.z)) h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add, LinearMap.comp_apply, A.exchange A.z t, A.exchange₂, ← hw, A.exchange t w]
  exact A.J.add_mem (hy x) (hW t)

variable {L R : Type*} [Field L] [Algebra L K] [CommRing R] [Algebra L R]
    (P : Pieces L R) (deg : R →ₗ[L] L) [FiniteDimensional L P.R] [FiniteDimensional L P.S]
    (ha : Anisotropic P deg) (hdim : Module.finrank L P.R = Module.finrank L P.S)

/-- Coordinate maps for degree one and degree two from the original graded
algebra over L to the pencil over K. Compatibility is required only on
ground vectors. -/
structure Coordinates (y z : P.T) (A : Pencil K n T) where
  t : P.T →ₗ[L] (T → K)
  r : P.R →ₗ[L] (n → K)
  faithful : Function.Injective t
  span : Submodule.span K (Set.range t) = ⊤
  ell : t P.ell = A.ell
  atY : t y = A.y
  atZ : t z = A.z
  atL : ∀ x, A.L (t x) = r (mul₁ P P.ell x)
  pairing : ∀ a b, A.B (r a) (r b) = algebraMap L K (GradedPencil.pairing P deg a b)
  action : ∀ x a, (A.M (t x)).mulVecLin (r a) = r (multiplier P deg ha hdim x a)

variable {P deg ha hdim} {y z : P.T} (E : Coordinates P deg ha hdim y z A)

theorem Coordinates.atProduct (x u : P.T) :
    (A.M (E.t x)).mulVecLin (A.L (E.t u)) = E.r (mul₁ P x u) := by
  rw [E.atL, E.action, multiplier_on_linear]

theorem Coordinates.moving_span :
    Submodule.span K (Set.range (E.r.comp (movingPieces P z).subtype)) = A.J := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, h⟩, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    change E.r (mul₁ P P.ell x + mul₁ P z u) ∈ A.J
    rw [map_add, ← E.atL, ← E.atProduct, E.atZ]
    exact A.J.add_mem (Submodule.mem_sup_left ⟨E.t x, rfl⟩)
      (Submodule.mem_sup_right ⟨E.t u, rfl⟩)
  · let W := Submodule.span K (Set.range (E.r.comp (movingPieces P z).subtype))
    have cover (f : (T → K) →ₗ[K] (n → K)) (h : ∀ x, f (E.t x) ∈ W) :
        LinearMap.range f ≤ W := by
      rintro _ ⟨x, rfl⟩
      have all : ⊤ ≤ W.comap f := by
        rw [← E.span, Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        exact h u
      exact all (show x ∈ ⊤ from Submodule.mem_top)
    apply sup_le
    · apply cover
      intro x
      rw [E.atL]
      exact Submodule.subset_span ⟨⟨_, Submodule.mem_sup_left ⟨x, rfl⟩⟩, rfl⟩
    · apply cover
      intro x
      change (A.M A.z).mulVecLin (A.L (E.t x)) ∈ W
      rw [← E.atZ, E.atProduct]
      exact Submodule.subset_span ⟨⟨_, Submodule.mem_sup_right ⟨x, rfl⟩⟩, rfl⟩

omit [FiniteDimensional L P.R] [FiniteDimensional L P.S] in
theorem pairing_zero (ha : Anisotropic P deg) (x : P.R) (hx : GradedPencil.pairing P deg x x = 0) : x = 0 :=
  ha x (by simpa only [pairing_apply] using hx)

/-- Membership in the moving space descends by testing the orthogonal
remainder against the ground pairing. -/
theorem Coordinates.reflect (a : P.R) (h : E.r a ∈ A.J) : a ∈ movingPieces P z := by
  let W := movingPieces P z
  let B := GradedPencil.pairing P deg
  have refl : B.IsRefl := fun x y hxy => (pairing_symm P deg y x).trans hxy
  have split : IsCompl W (B.orthogonal W) := by
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint refl).mpr
    exact Submodule.disjoint_def.mpr fun x hx hx' => pairing_zero ha x (hx' x hx)
  let b := W.projection _ split a
  have hb : b ∈ W := Submodule.projection_apply_mem split a
  have ortho : a - b ∈ B.orthogonal W := Submodule.sub_projection_mem split a
  have test : A.J ≤ LinearMap.ker (A.B (E.r (a - b))) := by
    rw [← E.moving_span, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change A.B (E.r (a - b)) (E.r x.val) = 0
    rw [A.symm, E.pairing, show GradedPencil.pairing P deg x.val (a - b) = 0 from ortho _ x.property,
      map_zero]
  have eq : B (a - b) a = 0 := by
    apply (algebraMap L K).injective
    rw [map_zero, ← E.pairing]
    exact test h
  have eq' : B (a - b) b = 0 := refl _ _ (ortho _ hb)
  have zero : a - b = 0 := pairing_zero ha _ (show B (a - b) (a - b) = 0 by rw [map_sub, eq, eq', sub_zero])
  exact (sub_eq_zero.mp zero).symm ▸ hb

include D E in
theorem Coordinates.invariant :
    movingPieces P z ∈ (multiplier P deg ha hdim y).invtSubmodule := by
  intro a h
  apply E.reflect
  rw [← E.action, E.atY]
  apply D.invariant
  rw [← E.moving_span]
  exact Submodule.subset_span ⟨⟨a, h⟩, rfl⟩

/-- The ground operator is the restriction of actual graded multiplication. -/
@[expose] noncomputable def Coordinates.ground (D : Directions F A)
    (E : Coordinates P deg ha hdim y z A) : Ground L (movingPieces P z) A where
  B := (GradedPencil.pairing P deg).restrict (movingPieces P z)
  Y := (multiplier P deg ha hdim y).restrict (E.invariant D)
  j := E.r.comp (movingPieces P z).subtype
  span := E.moving_span
  pairing a b := E.pairing a.val b.val
  action a := by
    change (A.M A.y).mulVecLin (E.r a.val) = E.r (multiplier P deg ha hdim y a.val)
    rw [← E.atY, E.action]
  an a h := Subtype.ext (pairing_zero ha a.val h)

include E in
/-- Recover the ground scalar by pairing ℓy with ℓ². -/
theorem Coordinates.descend (inj : Function.Injective A.L)
    {c : K} (h : A.y = c • A.ell) : ∃ d : L, y = d • P.ell := by
  let B := GradedPencil.pairing P deg
  let q := mul₁ P P.ell P.ell
  let u := mul₁ P P.ell y
  have eq : E.r q = A.L A.ell := by rw [← E.ell, E.atL]
  have ey : E.r u = c • E.r q := by
    rw [eq, ← E.atL, E.atY, h, map_smul]
  by_cases zero : B q q = 0
  · have hq := pairing_zero ha _ zero
    have hl : A.ell = 0 := inj (by rw [← eq, hq, map_zero, map_zero])
    refine ⟨0, E.faithful ?_⟩
    rw [E.atY, h, hl, smul_zero, zero_smul, map_zero]
  let d := B u q / B q q
  have hd : algebraMap L K d = c := by
    have hne : algebraMap L K (B q q) ≠ 0 := (map_ne_zero_iff _ (algebraMap L K).injective).mpr zero
    rw [show d = B u q / B q q from rfl, map_div₀, div_eq_iff hne, ← E.pairing, ← E.pairing,
      ey, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨d, E.faithful ?_⟩
  rw [E.atY, h, map_smul, E.ell, ← hd, IsScalarTower.algebraMap_smul]

/-- The ground minimal polynomial splits over the coordinate field. -/
@[expose] def Ground.Splits {V : Type*} [AddCommGroup V] [Module L V] (G : Ground L V A) : Prop :=
  ((minpoly L G.Y).map (algebraMap L K)).Splits

set_option backward.isDefEq.respectTransparency.types false in
/-- The algebraic conclusion of §1 on the original graded pieces,
assuming the two prolongations over the splitting field. -/
theorem Coordinates.two_form [Nonempty n] [PerfectField L] [CharZero K]
    (split : (E.ground D).Splits)
    (first : ∀ f : T → n → K, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → K, ∀ x, f x = (A.X x).mulVecLin u)
    (second : ∀ b : T → T → K, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • A.basis a) :
    ∃ c : L, y = c • P.ell := by
  have inj := A.injective second
  obtain ⟨_, h⟩ := (E.ground D).proportional D split inj first second
  exact E.descend inj h

#print axioms Pencil.injective
#print axioms Directions.invariant
#print axioms Coordinates.invariant
#print axioms Coordinates.two_form

end KiwiLean.P26a.PencilBridge
