module

public import KiwiLean.P26a.BasedPencil

public section

/-!
# Extending the multiplication pencil to a splitting field

Only the original field needs the anisotropy hypothesis. The coefficients
of the product matrices, Gram matrix and raw tensor are mapped into the
new field. We construct all multipliers there by linear extension and
verify the incidence and multiplication laws on spanning ground vectors.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.PencilBridge

noncomputable section

namespace Extension

variable {L K m n T : Type*} [Field L] [Field K] [Algebra L K]

@[expose] def up (K : Type*) [Field K] [Algebra L K] :
    (n → L) →ₗ[L] (n → K) where
  toFun x := algebraMap L K ∘ x
  map_add' x y := by funext i; exact map_add (algebraMap L K) _ _
  map_smul' c x := by
    funext i
    change algebraMap L K (c * x i) = c • algebraMap L K (x i)
    rw [map_mul, Algebra.smul_def]

theorem up_apply (x : n → L) (i : n) : up K x i = algebraMap L K (x i) := rfl

theorem up_injective : Function.Injective (up K (L := L) (n := n)) :=
  fun _ _ h => funext fun i => (algebraMap L K).injective (congrFun h i)

variable [Fintype n]

theorem up_mul (M : Matrix m n L) (x : n → L) :
    (M.map (algebraMap L K)).mulVecLin (up K x) = up K (M.mulVecLin x) :=
  funext fun i => ((algebraMap L K).map_mulVec M x i).symm

theorem extract_mul (M : Matrix m n L) (x : n → K) (l : K →ₗ[L] L) :
    M.mulVecLin (l ∘ x) = l ∘ ((M.map (algebraMap L K)).mulVecLin x) := by
  funext i
  change ∑ j, M i j * l (x j) = l (∑ j, algebraMap L K (M i j) * x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem injective_mul (M : Matrix m n L) (h : Function.Injective M.mulVecLin) :
    Function.Injective (M.map (algebraMap L K)).mulVecLin := by
  intro x y he
  funext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  have eq : l ∘ x = l ∘ y := h (by rw [extract_mul, extract_mul, he])
  exact congrFun eq i

theorem span_up {ι : Type*} (v : ι → n → L) (h : Submodule.span L (Set.range v) = ⊤) :
    Submodule.span K (Set.range (fun i => up K (v i))) = ⊤ := by
  classical
  let W := Submodule.span K (Set.range (fun i => up K (v i)))
  have mem (x : n → L) : up K x ∈ W := by
    have hx : x ∈ Submodule.span L (Set.range v) := h.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact Submodule.subset_span (Set.mem_range_self i)
    | zero => rw [map_zero]; exact W.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul K c]
      exact W.smul_mem _ ha
  apply top_unique
  rw [← (Pi.basisFun K n).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have eq : (Pi.basisFun K n) i = up K ((Pi.basisFun L n) i) := by
    funext j
    simp [Pi.basisFun_apply, Pi.single_apply, up_apply, apply_ite (algebraMap L K)]
  rw [eq]
  exact mem _

theorem ground_ext {U : Type*} [AddCommGroup U] [Module K U]
    (f g : (n → K) →ₗ[K] U) (same : ∀ a : n → L, f (up K a) = g (up K a)) (x : n → K) :
    f x = g x := by
  have hx : x ∈ Submodule.span K (Set.range (fun i => up K ((Pi.basisFun L n) i))) := by
    rw [span_up _ (Pi.basisFun L n).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha => obtain ⟨i, rfl⟩ := ha; exact same _
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

variable [Fintype T] [DecidableEq T] (K) (A : Pencil L n T)

@[expose] def lin : (T → K) →ₗ[K] (n → K) :=
  ((LinearMap.toMatrix' A.L).map (algebraMap L K)).mulVecLin

theorem lin_up (x : T → L) : lin K A (up K x) = up K (A.L x) := by
  rw [lin, up_mul, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]

@[expose] def mult : (T → K) →ₗ[K] Matrix n n K where
  toFun x := ∑ t, x t • (A.M (Pi.single t 1)).map (algebraMap L K)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
    smul_eq_mul, mul_smul]

theorem raw (x : T → K) (i j : n) :
    (A.G.map (algebraMap L K) * mult K A x) i j = dotProduct (up K (A.C i j)) x := by
  change (A.G.map (algebraMap L K) *
    ∑ t, x t • (A.M (Pi.single t 1)).map (algebraMap L K)) i j = _
  rw [Matrix.mul_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply, Matrix.map_apply, A.raw,
    dotProduct_single_one, smul_eq_mul, mul_comm, up_apply]

theorem mult_up (x : T → L) : mult K A (up K x) = (A.M x).map (algebraMap L K) := by
  let G := A.G.map (algebraMap L K)
  have eq : G * mult K A (up K x) = G * (A.M x).map (algebraMap L K) := by
    ext i j
    rw [show G = _ from rfl, raw, ← Matrix.map_mul, Matrix.map_apply, A.raw,
      RingHom.map_dotProduct]
    rfl
  ext i j
  have col := injective_mul (K := K) _ A.middle
    (a₁ := fun k => mult K A (up K x) k j) (a₂ := fun k => algebraMap L K (A.M x k j))
    (funext fun k => congrArg (fun H : Matrix n n K => H k j) eq)
  exact congrFun col i

@[expose] def evalAt (a : n → K) : (T → K) →ₗ[K] (n → K) where
  toFun x := (mult K A x).mulVecLin a
  map_add' x y := by rw [map_add, Matrix.mulVecLin_add, LinearMap.add_apply]
  map_smul' c x := by rw [map_smul (mult K A), Matrix.mulVecLin_apply, Matrix.smul_mulVec]; rfl

theorem product (t : T) (x : T → K) :
    ((A.X t).map (algebraMap L K)).mulVecLin x =
      (mult K A x).mulVecLin (lin K A (up K (A.basis t))) := by
  refine ground_ext (L := L) _ (evalAt K A (lin K A (up K (A.basis t)))) ?_ x
  intro a
  change ((A.X t).map (algebraMap L K)).mulVecLin (up K a) =
      (mult K A (up K a)).mulVecLin (lin K A (up K (A.basis t)))
  rw [up_mul, mult_up, lin_up, up_mul, A.product]

theorem exchange (x t : T → K) :
    (mult K A x).mulVecLin (lin K A t) = (mult K A t).mulVecLin (lin K A x) := by
  refine ground_ext (L := L) (evalAt K A (lin K A t)) ((mult K A t).mulVecLin.comp (lin K A)) ?_ x
  intro a
  refine ground_ext (L := L) ((mult K A (up K a)).mulVecLin.comp (lin K A))
    (evalAt K A (lin K A (up K a))) ?_ t
  intro b
  simp only [evalAt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, lin_up, mult_up,
    up_mul, A.exchange a b]

theorem exchange₂ (x t u : T → K) :
    (mult K A x).mulVecLin ((mult K A t).mulVecLin (lin K A u)) =
      (mult K A t).mulVecLin ((mult K A x).mulVecLin (lin K A u)) := by
  refine ground_ext (L := L) (evalAt K A ((mult K A t).mulVecLin (lin K A u)))
    ((mult K A t).mulVecLin.comp (evalAt K A (lin K A u))) ?_ x
  intro a
  refine ground_ext (L := L) ((mult K A (up K a)).mulVecLin.comp (evalAt K A (lin K A u)))
    (evalAt K A ((mult K A (up K a)).mulVecLin (lin K A u))) ?_ t
  intro b
  refine ground_ext (L := L) ((mult K A (up K a)).mulVecLin.comp
    ((mult K A (up K b)).mulVecLin.comp (lin K A))) ((mult K A (up K b)).mulVecLin.comp
    ((mult K A (up K a)).mulVecLin.comp (lin K A))) ?_ u
  intro c
  simp only [LinearMap.comp_apply, lin_up, mult_up, up_mul, A.exchange₂ a b c]

omit [DecidableEq T] in
theorem dot_up (a b : n → L) :
    dotProduct (up K a) (up K b) = algebraMap L K (dotProduct a b) :=
  ((algebraMap L K).map_dotProduct _ _).symm

end Extension

open Extension GradedPencil

variable {L K n T R : Type*} [Field L] [Field K] [Algebra L K] [Fintype n] [Fintype T]
    [DecidableEq T]
variable (K) (A : Pencil L n T)

/-- Scalar extension in the fixed ambient coordinates. -/
@[expose] def Pencil.extend : Pencil K n T where
  ell := up K A.ell
  z := up K A.z
  y := up K A.y
  basis i := up K (A.basis i)
  spanning := span_up _ A.spanning
  L := lin K A
  X t := (A.X t).map (algebraMap L K)
  M := mult K A
  G := A.G.map (algebraMap L K)
  B := LinearMap.mk₂ K (fun a b => dotProduct a ((A.G.map (algebraMap L K)).mulVecLin b))
    (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => by rw [map_add, dotProduct_add])
    (fun _ _ _ => by rw [map_smul, dotProduct_smul])
  C i j := up K (A.C i j)
  symmetric i j := by rw [A.symmetric]
  gram _ _ := rfl
  middle := injective_mul _ A.middle
  atEll i j := by rw [Matrix.map_apply, A.atEll, dot_up]
  raw := Extension.raw K A
  product := Extension.product K A
  exchange := Extension.exchange K A
  exchange₂ := Extension.exchange₂ K A
  generated := by
    simp only [up_mul]
    exact span_up _ A.generated
  special := by
    obtain ⟨w, hw⟩ := A.special
    refine ⟨up K w, ?_⟩
    rw [lin_up, lin_up, mult_up, up_mul, hw]

variable {A} [CommRing R] [Algebra L R] {P : Pieces L R} {deg : R →ₗ[L] L}
    [FiniteDimensional L P.R] [FiniteDimensional L P.S] {ha : Anisotropic P deg}
    {hdim : Module.finrank L P.R = Module.finrank L P.S} {y z : P.T}

@[expose] def Coordinates.extend (E : Coordinates P deg ha hdim y z A) :
    Coordinates P deg ha hdim y z (A.extend K) where
  t := (up K).comp E.t
  r := (up K).comp E.r
  faithful := up_injective.comp E.faithful
  span := span_up E.t E.span
  ell := congrArg (up K) E.ell
  atY := congrArg (up K) E.atY
  atZ := congrArg (up K) E.atZ
  atL x := by
    change lin K A (up K (E.t x)) = up K (E.r (mul₁ P P.ell x))
    rw [lin_up, E.atL]
  pairing a b := by
    change dotProduct (up K (E.r a)) ((A.G.map (algebraMap L K)).mulVecLin (up K (E.r b))) = _
    rw [up_mul, dot_up, ← A.gram, E.pairing]
    rfl
  action x a := by
    change (mult K A (up K (E.t x))).mulVecLin (up K (E.r a)) = up K _
    rw [mult_up, up_mul, E.action]

section Prolongation

variable [FiniteDimensional L K]

omit [DecidableEq T] [Fintype n] in
theorem expand (x : n → K) :
    x = ∑ i, (Module.finBasis L K) i • up K ((Module.finBasis L K).coord i ∘ x) := by
  funext j
  rw [Finset.sum_apply]
  refine Eq.trans ((Module.finBasis L K).sum_repr (x j)).symm ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, up_apply, Function.comp_apply, Module.Basis.coord_apply,
    Algebra.smul_def, smul_eq_mul, mul_comm]

/-- A solution of the symmetry equations over K splits into ground-field
solutions in any basis of the finite field extension. -/
theorem Pencil.extend_first
    (first : ∀ f : T → n → L, (∀ x t, (A.mt x).mulVecLin (f t) = (A.mt t).mulVecLin (f x)) →
      ∃ u : T → L, ∀ x, f x = (A.X x).mulVecLin u)
    (f : T → n → K) (h : ∀ x t, ((A.extend K).mt x).mulVecLin (f t) =
      ((A.extend K).mt t).mulVecLin (f x)) :
    ∃ u : T → K, ∀ x, f x = ((A.extend K).X x).mulVecLin u := by
  let b := Module.finBasis L K
  have ground (i) (x t : T) : (A.mt x).mulVecLin (b.coord i ∘ f t) =
      (A.mt t).mulVecLin (b.coord i ∘ f x) := by
    have hh := h x t
    change (mult K A (up K (A.basis x))).mulVecLin _ =
      (mult K A (up K (A.basis t))).mulVecLin _ at hh
    rw [mult_up, mult_up] at hh
    rw [extract_mul, extract_mul, Pencil.mt, Pencil.mt, hh]
  choose u hu using fun i => first _ (ground i)
  refine ⟨∑ i, b i • up K (u i), fun x => ?_⟩
  rw [map_sum]
  refine (expand (L := L) K (f x)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change b i • up K (b.coord i ∘ f x) = b i • ((A.X x).map (algebraMap L K)).mulVecLin (up K (u i))
  rw [hu i x, up_mul]

theorem Pencil.extend_second
    (second : ∀ b : T → T → L, (∀ x t, (A.X x).mulVecLin (b t) = (A.X t).mulVecLin (b x)) →
      ∃ c : L, ∀ a, b a = c • A.basis a)
    (g : T → T → K) (h : ∀ x t, ((A.extend K).X x).mulVecLin (g t) =
      ((A.extend K).X t).mulVecLin (g x)) :
    ∃ c : K, ∀ a, g a = c • (A.extend K).basis a := by
  let b := Module.finBasis L K
  have ground (i) (x t : T) : (A.X x).mulVecLin (b.coord i ∘ g t) =
      (A.X t).mulVecLin (b.coord i ∘ g x) := by
    rw [extract_mul, extract_mul]
    exact congrArg (fun v => b.coord i ∘ v) (h x t)
  choose c hc using fun i => second _ (ground i)
  refine ⟨∑ i, b i * algebraMap L K (c i), fun x => ?_⟩
  rw [Finset.sum_smul]
  refine (expand (L := L) K (g x)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  change b i • up K (b.coord i ∘ g x) = (b i * algebraMap L K (c i)) • up K (A.basis x)
  rw [hc i x, map_smul, mul_smul, IsScalarTower.algebraMap_smul]

end Prolongation

#print axioms Pencil.extend
#print axioms Coordinates.extend
#print axioms Pencil.extend_first
#print axioms Pencil.extend_second

end
end KiwiLean.P26a.PencilBridge
