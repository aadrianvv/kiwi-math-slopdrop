import KiwiLean.R189.MatchedZeroLayer

/-!
# Integer basis splice for a matched R189 peel

Given an arbitrary integer basis of the actual residual zero layer,
append a value-one vector in the first projected lattice, lift that
basis through the actual transverse map, and prepend the actual primal
primitive vector. This implements the basis assertion in PROOF.md:311;
the orthogonal length identities are a separate chapter.
-/

noncomputable section

open Set Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.PrimitiveDualLayers KiwiLean.R189.MatchedZeroLayer
open scoped InnerProductSpace

namespace KiwiLean.R189.MatchedBasisSplice

/-- Split a genuine exact sequence with free quotient, retaining both
the specified inclusion and the specified quotient map. -/
theorem exists_linear_split_with_maps {K M N : Type*}
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    (incl : K →ₗ[ℤ] M) (quot : M →ₗ[ℤ] N)
    (inclInjective : Function.Injective incl) (quotSurjective : Function.Surjective quot)
    (exactMaps : LinearMap.range incl = LinearMap.ker quot) :
    ∃ e : (K × N) ≃ₗ[ℤ] M, (∀ k, e (k, 0) = incl k) ∧ ∀ k q, quot (e (k, q)) = q := by
  obtain ⟨lift, liftRight⟩ :=
    quot.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr quotSurjective)
  have liftApply (q : N) : quot (lift q) = q := DFunLike.congr_fun liftRight q
  have kills (k : K) : quot (incl k) = 0 :=
    LinearMap.mem_ker.mp (exactMaps ▸ LinearMap.mem_range_self incl k)
  let combine : K × N →ₗ[ℤ] M := incl.coprod lift
  have combineQuot (k : K) (q : N) : quot (combine (k, q)) = q := by
    change quot (incl k + lift q) = q
    rw [map_add, kills, liftApply, zero_add]
  have combineInjective : Function.Injective combine := by
    rintro ⟨k, q⟩ ⟨k', q'⟩ equal
    have qEq : q = q' := by simpa only [combineQuot] using congrArg quot equal
    subst q'
    change incl k + lift q = incl k' + lift q at equal
    exact Prod.ext (inclInjective (add_right_cancel equal)) rfl
  have combineSurjective : Function.Surjective combine := by
    intro x
    let q := quot x
    have inKer : x - lift q ∈ LinearMap.ker quot := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, liftApply, sub_self]
    obtain ⟨k, hk⟩ := LinearMap.mem_range.mp (exactMaps.symm ▸ inKer)
    refine ⟨(k, q), ?_⟩
    change incl k + lift q = x
    rw [hk, sub_add_cancel]
  let e := LinearEquiv.ofBijective combine ⟨combineInjective, combineSurjective⟩
  refine ⟨e, ?_, combineQuot⟩
  intro k
  change incl k + lift 0 = incl k
  rw [map_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The true primal projection as a surjective linear map on lattice
points into the intrinsic projection. -/
def projectOnLattice (L : Submodule ℤ E) (v : L) (vNonzero : (v : E) ≠ 0) :
    L →ₗ[ℤ] intrinsicProject L (v : E) :=
  (((transverseToPlane (v : E) vNonzero).restrictScalars ℤ).comp L.subtype).codRestrict
    (intrinsicProject L (v : E)) (fun x => mem_project.mpr ⟨x, x.2, rfl⟩)

theorem projectOnLattice_coe (L : Submodule ℤ E) (v : L) (vNonzero : (v : E) ≠ 0) (x : L) :
    ((projectOnLattice L v vNonzero x : realNormalPlane (v : E)) : E) = transverse (v : E) (x : E) := rfl

theorem projectOnLattice_surjective (L : Submodule ℤ E) (v : L) (vNonzero : (v : E) ≠ 0) :
    Function.Surjective (projectOnLattice L v vNonzero) := by
  intro y
  obtain ⟨x, hx, he⟩ := mem_project.mp (show ((y.1 : realNormalPlane (v : E)) : E) ∈
    project (v : E) L from y.2)
  exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext he)⟩

/-- The kernel of the primal map is exactly the specified integer line,
using the source's saturated-line definition of primitiveness. -/
theorem projectOnLattice_ker_eq_range (L : Submodule ℤ E) (v : L) (vNonzero : (v : E) ≠ 0)
    (primitive : SaturatedLine L v) :
    LinearMap.range ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v) =
      LinearMap.ker (projectOnLattice L v vNonzero) := by
  let proj := projectOnLattice L v vNonzero
  have vKilled : proj v = 0 := Subtype.ext (Subtype.ext (transverse_self vNonzero))
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    change m • v ∈ LinearMap.ker proj
    rw [LinearMap.mem_ker, map_smul, vKilled, smul_zero]
  · intro xKer
    have ambientZero : transverse (v : E) (x : E) = 0 :=
      congrArg (fun y : intrinsicProject L (v : E) => (y.1 : E)) (LinearMap.mem_ker.mp xKer)
    have realLine : (x : E) ∈ Submodule.span ℝ {(v : E)} := by
      apply Submodule.mem_span_singleton.mpr
      refine ⟨⟪(v : E), (x : E)⟫_ℝ / ‖(v : E)‖ ^ 2, ?_⟩
      exact (sub_eq_zero.mp ambientZero).symm
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp (primitive x realLine)
    exact ⟨m, hm⟩

/-- Prepend the actual primal point after lifting each member of any
basis of the intrinsic projected lattice. -/
theorem exists_basis_prepending_projected_lifts (L : Submodule ℤ E)
    {v : L} (vNonzero : (v : E) ≠ 0) (primitive : SaturatedLine L v) {n : ℕ}
    (b : Basis (Fin n) ℤ (intrinsicProject L (v : E))) :
    ∃ c : Basis (Fin (n + 1)) ℤ L, c 0 = v ∧
      ∀ i : Fin n, projectOnLattice L v vNonzero (c i.succ) = b i := by
  let incl := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v
  let quot := projectOnLattice L v vNonzero
  have inclInj : Function.Injective incl := by
    intro m k eq
    have ambient : (m : ℝ) • (v : E) = (k : ℝ) • (v : E) := by
      simpa only [incl, LinearMap.smulRight_apply, LinearMap.id_apply,
        ← Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul] using congrArg (fun z : L => (z : E)) eq
    exact Int.cast_injective (smul_left_injective ℝ vNonzero ambient)
  have : Module.Free ℤ (intrinsicProject L (v : E)) := Module.Free.of_basis b
  obtain ⟨e, eHead, eTail⟩ := exists_linear_split_with_maps incl quot inclInj
    (projectOnLattice_surjective L v vNonzero) (projectOnLattice_ker_eq_range L v vNonzero primitive)
  let t := (Basis.singleton (Fin 1) ℤ).prod b
  let reindex : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have headIndex : reindex.symm (0 : Fin (n + 1)) = Sum.inl (0 : Fin 1) := by
    apply reindex.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  have tailIndex (i : Fin n) : reindex.symm i.succ = Sum.inr i := by
    apply reindex.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [reindex, finSumFinEquiv_apply_right]
  let c := (t.map e).reindex reindex
  refine ⟨c, ?_, ?_⟩
  · have firstProd : t (Sum.inl (0 : Fin 1)) = (1, 0) := by
      ext <;> simp [t]
    simp only [c, Basis.reindex_apply, Basis.map_apply]
    rw [headIndex, firstProd, eHead]
    exact one_smul ℤ v
  · intro i
    have tailProd : t (Sum.inr i) = (0, b i) := by
      ext <;> simp [t]
    simp only [c, Basis.reindex_apply, Basis.map_apply]
    change quot (e (t (reindex.symm i.succ))) = b i
    rw [tailIndex, tailProd, eTail]

variable [FiniteDimensional ℝ E]

/-- The primitive normal yields a surjective integral functional
agreeing with its actual Euclidean pairing, and a point of value one. -/
theorem exists_integral_normal_functional (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (w : integralDual L) (wNonzero : w ≠ 0)
    (primitive : SaturatedLine (integralDual L) w) :
    ∃ (f : L →ₗ[ℤ] ℤ) (anchor : L), f anchor = 1 ∧ ∀ x : L, (f x : ℝ) = ⟪(w : E), (x : E)⟫_ℝ := by
  obtain ⟨n, b, pair⟩ := exists_basis_adapted_to_primitive_normal L w wNonzero primitive
  let f : L →ₗ[ℤ] ℤ :=
    { toFun := fun x => b.repr x 0
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun a x => by rw [map_smul]; rfl }
  refine ⟨f, b 0, ?_, ?_⟩
  · change b.repr (b 0) 0 = 1
    simp
  · intro x
    exact (pairing_eq_first_coordinate (w : E) b pair x).symm

/-- The actual embedding of the intrinsic zero layer in the old
projected lattice. -/
def zeroLayerIncl (L : Submodule ℤ E) (w : E) :
    intrinsicZeroLayer L w →ₗ[ℤ] L where
  toFun x := ⟨(x.1 : E), x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
theorem zeroLayerIncl_injective (L : Submodule ℤ E) (w : E) :
    Function.Injective (zeroLayerIncl L w) := by
  intro x y eq
  exact Subtype.ext (Subtype.ext (congrArg (fun x : L => (x : E)) eq))

omit [FiniteDimensional ℝ E] in
theorem zeroLayerIncl_range_eq_ker (L : Submodule ℤ E) (w : E)
    (f : L →ₗ[ℤ] ℤ) (agreement : ∀ x : L, (f x : ℝ) = ⟪w, (x : E)⟫_ℝ) :
    LinearMap.range (zeroLayerIncl L w) = LinearMap.ker f := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    have zero : (f (zeroLayerIncl L w y) : ℝ) = 0 :=
      (agreement _).trans (mem_normalPlane.mp y.1.2)
    exact_mod_cast zero
  · intro hx
    have perp : (x : E) ∈ realNormalPlane w := by
      apply mem_normalPlane.mpr
      rw [← agreement x, LinearMap.mem_ker.mp hx, Int.cast_zero]
    exact ⟨⟨⟨x, perp⟩, x.2⟩, Subtype.ext rfl⟩

/-- Append a value-one anchor to any prescribed basis of the intrinsic
zero layer. The earlier vectors are exactly the embedded given basis. -/
theorem exists_basis_appending_zeroLayer (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {w : integralDual L}
    (wNonzero : w ≠ 0) (wPrimitive : SaturatedLine (integralDual L) w) {n : ℕ}
    (b : Basis (Fin n) ℤ (intrinsicZeroLayer L (w : E))) :
    ∃ c : Basis (Fin (n + 1)) ℤ L,
      (∀ i : Fin n, c i.castSucc = zeroLayerIncl L (w : E) (b i)) ∧
      ⟪(w : E), (c (Fin.last n) : E)⟫_ℝ = 1 := by
  obtain ⟨f, anchor, one, agreement⟩ := exists_integral_normal_functional L w wNonzero wPrimitive
  have onto : Function.Surjective f := by
    intro m
    exact ⟨m • anchor, by rw [map_smul, one]; simp⟩
  obtain ⟨e, eHead, eTail⟩ := exists_linear_split_with_maps (zeroLayerIncl L (w : E)) f
    (zeroLayerIncl_injective L (w : E)) onto (zeroLayerIncl_range_eq_ker L (w : E) f agreement)
  let product := b.prod (Basis.singleton (Fin 1) ℤ)
  let c := (product.map e).reindex finSumFinEquiv
  refine ⟨c, ?_, ?_⟩
  · intro i
    have prodHead : product (Sum.inl i) = (b i, 0) := by ext <;> simp [product]
    simp only [c, Basis.reindex_apply, Basis.map_apply]
    rw [finSumFinEquiv_symm_apply_castSucc, prodHead, eHead]
  · have prodLast : product (Sum.inr (0 : Fin 1)) = (0, 1) := by
      ext <;> simp [product]
    rw [← agreement]
    simp only [c, Basis.reindex_apply, Basis.map_apply]
    rw [finSumFinEquiv_symm_last, prodLast, eTail, Int.cast_one]

/-- Full integer basis splice for the actual matched primitive pair,
retaining both a literal first point and a literal last pairing of one. -/
theorem exists_basis_splice_matched (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : L} (vNonzero : (v : E) ≠ 0) (vPrimitive : SaturatedLine L v)
    {w : integralDual (intrinsicProject L (v : E))} (wNonzero : w ≠ 0)
    (wPrimitive : SaturatedLine (integralDual (intrinsicProject L (v : E))) w) {n : ℕ}
    (b : Basis (Fin n) ℤ (intrinsicZeroLayer (intrinsicProject L (v : E))
      (w : realNormalPlane (v : E)))) :
    ∃ (b' : Basis (Fin (n + 1)) ℤ (intrinsicProject L (v : E)))
      (c : Basis (Fin ((n + 1) + 1)) ℤ L),
      c 0 = v ∧
      (∀ i : Fin (n + 1), projectOnLattice L v vNonzero (c i.succ) = b' i) ∧
      (∀ i : Fin n, b' i.castSucc = zeroLayerIncl (intrinsicProject L (v : E))
        (w : realNormalPlane (v : E)) (b i)) ∧
      ⟪(w : realNormalPlane (v : E)), (b' (Fin.last n) : realNormalPlane (v : E))⟫_ℝ = 1 := by
  have : DiscreteTopology (intrinsicProject L (v : E)) := intrinsicProject_discrete L v vNonzero
  have : IsZLattice ℝ (intrinsicProject L (v : E)) := intrinsicProject_isZLattice L v vNonzero
  obtain ⟨b', bEarly, bLast⟩ := exists_basis_appending_zeroLayer
    (intrinsicProject L (v : E)) wNonzero wPrimitive b
  obtain ⟨c, cFirst, cLifts⟩ := exists_basis_prepending_projected_lifts L vNonzero vPrimitive b'
  exact ⟨b', c, cFirst, cLifts, bEarly, bLast⟩

end KiwiLean.R189.MatchedBasisSplice
