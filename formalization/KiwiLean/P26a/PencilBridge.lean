module

public import KiwiLean.P26a.ProjectedScalar
public import KiwiLean.P26a.MovingSubspace

public section

/-!
# From a fixed multiplication tensor to the two-form conclusion

In coordinates the tensor C has entries deg(xₖ aᵢ aⱼ), so the raw matrix
G Mₓ is linear in x with constant coefficients. This gives both families
of derivatives in §3 of P26a from the ordinary multiplication relations
of §2. No derivative identities for M, G, P or Y are inputs.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

open MovingSubspace ProjectorJet PencilAdvance

variable {F K n T ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype n] [Fintype T]

/-- Coordinates after passing to a splitting field. L is multiplication
by ℓ in degree one, X t is multiplication by a fixed basis vector, and
M x is the normalized degree-two multiplier. -/
structure Pencil (K n T : Type*) [Field K] [Fintype n] [Fintype T] where
  ell : T → K
  z : T → K
  y : T → K
  basis : T → T → K
  spanning : Submodule.span K (Set.range basis) = ⊤
  L : (T → K) →ₗ[K] (n → K)
  X : T → Matrix n T K
  M : (T → K) → Matrix n n K
  G : Matrix n n K
  B : LinearMap.BilinForm K (n → K)
  C : n → n → T → K
  symmetric : ∀ i j, C i j = C j i
  gram : ∀ a b, B a b = dotProduct a (G.mulVecLin b)
  middle : Function.Injective G.mulVecLin
  atEll : ∀ i j, G i j = dotProduct (C i j) ell
  raw : ∀ x i j, (G * M x) i j = dotProduct (C i j) x
  product : ∀ t x, (X t).mulVecLin x = (M x).mulVecLin (L (basis t))
  exchange : ∀ x t, (M x).mulVecLin (L t) = (M t).mulVecLin (L x)
  exchange₂ : ∀ x t u, (M x).mulVecLin ((M t).mulVecLin (L u)) =
    (M t).mulVecLin ((M x).mulVecLin (L u))
  generated : Submodule.span K (Set.range (fun r : T × T =>
    (X r.1).mulVecLin (basis r.2))) = ⊤
  special : (M y).mulVecLin (L z) ∈ LinearMap.range L

variable (A : Pencil K n T)

abbrev Pencil.J := moving A.L (fun x => (A.M x).mulVecLin) A.z
abbrev Pencil.lt (t : T) := A.L (A.basis t)
abbrev Pencil.zt (t : T) := (A.M A.z).mulVecLin (A.lt t)
abbrev Pencil.mt (t : T) := A.M (A.basis t)

theorem Pencil.cancel : Function.Injective (fun H : Matrix n n K => A.G * H) := by
  intro U V h
  ext i j
  have hh : A.G.mulVecLin (fun k => U k j) = A.G.mulVecLin (fun k => V k j) := by
    funext k
    exact congrArg (fun H : Matrix n n K => H k j) h
  exact congrFun (A.middle hh) i

theorem Pencil.unit (a : n → K) : (A.M A.ell).mulVecLin a = a := by
  have eq : A.G * A.M A.ell = A.G := by
    ext i j
    rw [A.raw, A.atEll]
  apply A.middle
  simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply] using
    congrArg (fun H : Matrix n n K => H.mulVecLin a) eq

theorem Pencil.symm (a b : n → K) : A.B a b = A.B b a := by
  have eq : A.G.transpose = A.G := by
    ext i j
    rw [Matrix.transpose_apply, A.atEll, A.atEll, A.symmetric]
  rw [A.gram, A.gram, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  simpa only [eq] using Matrix.dotProduct_transpose_mulVec A.G a b

theorem Pencil.self (x : T → K) (a b : n → K) :
    A.B ((A.M x).mulVecLin a) b = A.B a ((A.M x).mulVecLin b) := by
  have eq : (A.G * A.M x).transpose = A.G * A.M x := by
    ext i j
    rw [Matrix.transpose_apply, A.raw, A.raw, A.symmetric]
  rw [A.symm, A.gram, A.gram]
  simpa only [eq, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
    Matrix.dotProduct_transpose_mulVec (A.G * A.M x) b a

theorem Pencil.separate (a : n → K) (h : ∀ b, A.B a b = 0) : a = 0 := by
  classical
  apply A.middle
  rw [map_zero]
  funext i
  have hh := h (Pi.single i 1)
  rw [A.symm, A.gram, single_one_dotProduct] at hh
  exact hh

/-- Only coordinates of the original structure tensors are held fixed. -/
structure Directions (F : Type*) [Field F] [Algebra F K] (A : Pencil K n T) where
  dl : T → Derivation F K K
  dz : T → Derivation F K K
  lell : ∀ t, dvec (dl t) A.ell = A.basis t
  zell : ∀ t, dvec (dz t) A.ell = 0
  zz : ∀ t, dvec (dz t) A.z = A.basis t
  lC : ∀ t i j, dvec (dl t) (A.C i j) = 0
  zC : ∀ t i j, dvec (dz t) (A.C i j) = 0
  lX : ∀ t x i, dvec (dl t) (A.X x i) = 0
  zX : ∀ t x i, dvec (dz t) (A.X x i) = 0
  commute : ∀ a u b, dz a (dl u b) = dl u (dz a b)

theorem Pencil.dRaw (d : Derivation F K K) (fixed : ∀ i j, dvec d (A.C i j) = 0)
    (x : T → K) : diff d (A.G * A.M x) = A.G * A.M (dvec d x) := by
  ext i j
  rw [diff, A.raw, A.raw, d_dot, fixed, zero_dotProduct, zero_add]

theorem Pencil.dGram (d : Derivation F K K) (fixed : ∀ i j, dvec d (A.C i j) = 0) :
    diff d A.G = A.G * A.M (dvec d A.ell) := by
  ext i j
  rw [diff, A.atEll, A.raw, d_dot, fixed, zero_dotProduct, zero_add]

theorem Pencil.dProduct (d : Derivation F K K) (fixed : ∀ t i, dvec d (A.X t i) = 0)
    (t : T) (x : T → K) : dvec d ((A.M x).mulVecLin (A.lt t)) =
      (A.M (dvec d x)).mulVecLin (A.lt t) := by
  unfold Pencil.lt
  rw [← A.product, ← A.product]
  funext i
  change d (dotProduct (A.X t i) x) = dotProduct (A.X t i) (dvec d x)
  rw [d_dot, fixed, zero_dotProduct, zero_add]

variable {A} (D : Directions F A)

theorem Directions.zGram (u : T) : diff (D.dz u) A.G = 0 := by
  rw [A.dGram _ (D.zC u), D.zell]
  ext i j
  rw [A.raw, dotProduct_zero, Matrix.zero_apply]

theorem Directions.zMultiplier (u t : T) : diff (D.dz u) (A.mt t) = 0 := by
  have hh := A.dRaw (D.dz u) (D.zC u) (A.basis t)
  have fixed : dvec (D.dz u) (A.basis t) = 0 := by
    rw [← D.lell]
    funext i
    change D.dz u (D.dl t (A.ell i)) = 0
    rw [D.commute, show D.dz u (A.ell i) = 0 from congrFun (D.zell u) i, map_zero]
  rw [product_rule, D.zGram, zero_mul, zero_add, fixed] at hh
  apply A.cancel
  change A.G * diff (D.dz u) (A.M (A.basis t)) = A.G * 0
  rw [hh, mul_zero]
  ext i j
  rw [A.raw, dotProduct_zero, Matrix.zero_apply]

variable {v : ι → n → K} {e : ι → K}

/-- The eigenvectors are assumed to span precisely the moving space. -/
structure Spectrum (A : Pencil K n T) (v : ι → n → K) (e : ι → K) : Prop where
  span : Submodule.span K (Set.range v) = A.J
  eigen : ∀ i, (A.M A.y).mulVecLin (v i) = e i • v i

variable [CharZero K] (S : Spectrum A v e)

include S in
theorem Spectrum.off (x : T → K) (i j : ι) (hne : e i ≠ e j) :
    A.B ((A.M x).mulVecLin (v i)) (v j) = 0 := by
  have mem (k : ι) : v k ∈ A.J := S.span ▸ Submodule.subset_span (Set.mem_range_self k)
  exact distinct_eigenblocks A.B A.symm A.L (fun t => (A.M t).mulVecLin)
    A.self A.exchange A.exchange₂ A.y A.z A.special x (mem i) (mem j) hne (S.eigen i) (S.eigen j)

include S in
/-- In particular, differentiation in either family only needs the
ordinary compressed commutator result, even for nonconstant y. -/
theorem Spectrum.derivative_off (d : Derivation F K K) (fixed : ∀ i j, dvec d (A.C i j) = 0)
    (i j : ι) (hne : e i ≠ e j) : A.B ((diff d (A.M A.y)).mulVecLin (v i)) (v j) = 0 := by
  exact derivative_cross_of_multiplier d A.G (A.G * A.M A.y) (A.M A.y)
    (A.M (dvec d A.y)) (A.M (dvec d A.ell)) A.cancel rfl (A.dRaw d fixed A.y).symm
    (A.dGram d fixed).symm A.B (v i) (v j) (e i) (S.eigen i) (S.off _ i j hne) (S.off _ i j hne)

include S in
theorem Spectrum.products : Products A.B A.G A.lt A.mt D.dl v e where
  gram := A.gram
  dGram u := by rw [A.dGram _ (D.lC u), D.lell]
  dL u t := by
    have hh := A.dProduct (D.dl u) (D.lX u) t A.ell
    rw [A.unit, D.lell] at hh
    exact hh
  self u := A.self (A.basis u)
  inside t := by
    rw [S.span]
    exact Submodule.mem_sup_left ⟨A.basis t, rfl⟩
  off u := S.off (A.basis u)
  span := by
    have eq : (fun r : T × T => (A.mt r.1).mulVecLin (A.lt r.2)) =
        (fun r : T × T => (A.X r.1).mulVecLin (A.basis r.2)) := by
      funext r
      rw [A.product, A.exchange]
    rw [eq, A.generated]
  separate := A.separate

include S in
theorem Spectrum.variations : Variations A.B A.G (A.M A.y) A.lt A.zt A.mt D.dl D.dz v e where
  insideZ t := by
    rw [S.span]
    exact Submodule.mem_sup_right ⟨A.basis t, rfl⟩
  dG := D.zGram
  dL u t := by
    have hh := A.dProduct (D.dz u) (D.zX u) t A.ell
    rw [A.unit, D.zell, Pencil.lt, ← A.product, map_zero] at hh
    exact hh
  dZ u t := by
    have hh := A.dProduct (D.dz u) (D.zX u) t A.z
    rw [D.zz] at hh
    exact hh
  dM := D.zMultiplier
  commute := D.commute
  offL u := S.derivative_off (D.dl u) (D.lC u)
  offZ u := S.derivative_off (D.dz u) (D.zC u)

omit [CharZero K] in
include S in
theorem Spectrum.separates
    (nondeg : ∀ a ∈ A.J, (∀ b ∈ A.J, A.B b a = 0) → a = 0) (i : ι)
    (hl : ∀ t, A.B (A.lt t) (v i) = 0) (hz : ∀ t, A.B (A.zt t) (v i) = 0) : v i = 0 := by
  apply nondeg _ (S.span ▸ Submodule.subset_span (Set.mem_range_self i))
  have liftTest (H : (T → K) →ₗ[K] (n → K)) (h : ∀ t, A.B (H (A.basis t)) (v i) = 0)
      (x : T → K) : A.B (H x) (v i) = 0 := by
    have hx : x ∈ Submodule.span K (Set.range A.basis) := by rw [A.spanning]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨t, rfl⟩ := ha; exact h t
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]
  intro b hb
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
  rw [map_add, LinearMap.add_apply, liftTest A.L hl,
    liftTest ((A.M A.z).mulVecLin.comp A.L) hz, add_zero]

include D S in
/-- The two-form conclusion over the current coefficient field. In addition
to the multiplication tensor and incidence relation the inputs are the
two prolongations of §1, degree-one injectivity, and the spectral data on
the nondegenerate moving space. No off-diagonal vanishing is assumed. -/
theorem two_form
    (injective : Function.Injective A.L)
    (nondeg : ∀ a ∈ A.J, (∀ b ∈ A.J, A.B b a = 0) → a = 0)
    (first : ∀ f : T → n → K, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → K, ∀ x, f x = (A.X x).mulVecLin u)
    (second : ∀ b : T → T → K, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : K, ∀ a, b a = c • A.basis a)
    {P : Matrix n n K} {p : ι → K}
    (blocks : Blocks A.B P (A.M A.y) v p e)
    (k : ι) (active : v k ≠ 0) (selected : p k = 1)
    (single : ∀ i, p i = 1 → e i = e k) :
    A.y = e k • A.ell := by
  have prod := S.products D
  have scalar := projected_scalar blocks prod (S.variations D) A.basis A.X
    (fun a x i j => congrFun (D.lX a x i) j)
    (fun x t => (A.product x (A.basis t)).trans (A.exchange _ _))
    (fun x t => A.exchange _ _) first second
  have inside : A.L A.ell ∈ Submodule.span K (Set.range v) := by
    rw [S.span]
    exact Submodule.mem_sup_left ⟨A.ell, rfl⟩
  have hh := blocks.scalar_on_moving A.lt A.zt (A.M A.z) prod.inside (fun _ => rfl)
    (S.off A.z) (S.separates nondeg) scalar k active selected single inside
  rw [A.exchange, A.unit] at hh
  apply injective
  rw [map_smul]
  exact hh

#print axioms Spectrum.derivative_off
#print axioms Spectrum.variations
#print axioms two_form

end KiwiLean.P26a.PencilBridge
