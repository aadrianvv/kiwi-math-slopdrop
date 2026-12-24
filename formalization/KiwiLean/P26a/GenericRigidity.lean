module

public import KiwiLean.P26a.RigidityMatrix
public import KiwiLean.P26a.RankTransfer
public import Mathlib.Basic.Real.Basic

public section

/-!
# Generic rigidity over the reals

The maps from skew motions to velocities and from velocities to edge
strains form a polynomial complex in the point coordinates. Both ranks
can only increase at a generic real placement. Exactness therefore
passes from any characteristic-zero realization to the generic one.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.RigidityMatrix

open Koszul GradedPencil PencilBridge RankTransfer

variable {V R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

abbrev Parameters (m : ℕ) := Fin m × Option (Fin m)

/-- The infinitesimal edge-length equations. -/
@[expose] def strain (E : V → V → Prop) (p : V → Fin m → R) :
    (V × Fin m → R) →ₗ[R] (Slots E → R) where
  toFun x e := dotProduct (p e.val.1 - p e.val.2)
    (fun i => x (e.val.1, i) - x (e.val.2, i))
  map_add' x y := by
    funext e
    simp only [dotProduct, Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext e
    simp only [dotProduct, Pi.smul_apply, RingHom.id_apply, ← smul_sub, mul_smul_comm,
      Finset.smul_sum]

/-- Linear parameters for translations and infinitesimal rotations.
The skew part of a free matrix is used to get a fixed parameter space
for all placements over any field of characteristic zero. -/
@[expose] def trivialMap (p : V → Fin m → R) :
    (Parameters m → R) →ₗ[R] (V × Fin m → R) where
  toFun c x := c (x.2, none) +
    ∑ j, (c (x.2, some j) - c (j, some x.2)) * p x.1 j
  map_add' c d := by
    funext x
    simp only [Pi.add_apply, add_sub_add_comm, add_mul, Finset.sum_add_distrib]
    rw [add_add_add_comm]
  map_smul' a c := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sub, smul_mul_assoc, smul_add,
      Finset.smul_sum]

theorem strain_map (E : V → V → Prop) (p : V → Fin m → R) (φ : R →+* S)
    (x : V × Fin m → R) :
    φ ∘ strain E p x = strain E (fun v i => φ (p v i)) (φ ∘ x) := by
  funext e
  simp only [Function.comp_apply, strain, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
    Pi.sub_apply, map_sum, map_mul, map_sub]

theorem trivialMap_map (p : V → Fin m → R) (φ : R →+* S) (x : Parameters m → R) :
    φ ∘ trivialMap p x = trivialMap (fun v i => φ (p v i)) (φ ∘ x) := by
  funext e
  simp only [Function.comp_apply, trivialMap, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    map_sum, map_mul, map_sub]

variable {L K : Type*} [Field L] [Field K] {p : V → Fin m → L} {E : V → V → Prop}

theorem mem_ker (x : V × Fin m → L) :
    x ∈ (strain E p).ker ↔ Motion E p (fun v i => x (v, i)) := by
  constructor
  · intro h v w he
    exact congrFun (LinearMap.mem_ker.mp h) ⟨(v, w), Or.inr he⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨⟨v, w⟩, he⟩ := e
    change v = w ∨ E v w at he
    change dotProduct (p v - p w) (fun i => x (v, i) - x (w, i)) = 0
    rcases he with rfl | edge
    · rw [sub_self, zero_dotProduct]
    · exact h v w edge

theorem rigid_of_exact (h : (strain E p).ker ≤ (trivialMap p).range) : Rigid E p := by
  intro u hu
  obtain ⟨c, hc⟩ := h ((mem_ker (E := E) (p := p) (fun x => u x.1 x.2)).mpr hu)
  exact ⟨fun i => c (i, none), fun i j => c (i, some j) - c (j, some i),
    fun _ _ => (neg_sub _ _).symm, fun v i => congrFun hc.symm (v, i)⟩

variable [CharZero L]

theorem exact_of_rigid (h : Rigid E p) : (strain E p).ker ≤ (trivialMap p).range := by
  intro x hx
  obtain ⟨b, S, skew, dec⟩ := h _ ((mem_ker x).mp hx)
  let c : Parameters m → L := fun e => e.2.elim (b e.1) (fun j => S e.1 j / 2)
  refine ⟨c, ?_⟩
  funext e
  obtain ⟨v, i⟩ := e
  change b i + ∑ j, (S i j / 2 - S j i / 2) * p v j = x (v, i)
  rw [dec v i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [skew j i]
  ring

theorem complex (E : V → V → Prop) (p : V → Fin m → L) :
    (trivialMap p).range ≤ (strain E p).ker := by
  rintro _ ⟨c, rfl⟩
  rw [mem_ker]
  intro v w _
  let d := p v - p w
  have eq (i : Fin m) : trivialMap p c (v, i) - trivialMap p c (w, i) =
      ∑ j, (c (i, some j) - c (j, some i)) * d j := by
    simp only [trivialMap, LinearMap.coe_mk, AddHom.coe_mk, add_sub_add_left_eq_sub,
      d, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  change ∑ i, d i * (trivialMap p c (v, i) - trivialMap p c (w, i)) = 0
  simp only [eq, Finset.mul_sum]
  apply (mul_eq_zero.mp (show (2 : L) * _ = 0 from ?_)).resolve_left two_ne_zero
  rw [two_mul, add_eq_zero_iff_eq_neg]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [Fintype V] [CharZero K]

/-- Rigidity at any placement over a characteristic-zero field implies
rigidity at every placement with coordinates algebraically independent
over the rationals. -/
theorem generic_of_rigid (h : Rigid E p) (q : V → Fin m → K)
    (hq : AlgebraicIndependent ℚ (fun x : V × Fin m => q x.1 x.2)) : Rigid E q := by
  classical
  let A := MvPolynomial (V × Fin m) ℚ
  let X : V → Fin m → A := fun v i => MvPolynomial.X (v, i)
  let f : A →+* L := (MvPolynomial.aeval (fun x : V × Fin m => p x.1 x.2)).toRingHom
  let g : A →+* K := (MvPolynomial.aeval (fun x : V × Fin m => q x.1 x.2)).toRingHom
  have hg : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp hq
  have fp : (fun v i => f (X v i)) = p := by
    funext v i
    exact MvPolynomial.aeval_X _ _
  have gq : (fun v i => g (X v i)) = q := by
    funext v i
    exact MvPolynomial.aeval_X _ _
  apply rigid_of_exact
  refine exact_at_generic _ _ _ _ ?_ ?_ (exact_of_rigid h) (complex E q)
  · apply range_le f g hg (trivialMap X)
    · intro x; rw [trivialMap_map, fp]
    · intro x; rw [trivialMap_map, gq]
  · apply range_le f g hg (strain E X)
    · intro x; rw [strain_map, fp]
    · intro x; rw [strain_map, gq]

variable {F A n T : Type*} [CommRing A] [Algebra L A] {P : Pieces L A}
    [FiniteDimensional L P.R] [FiniteDimensional L P.S] {B : Based n T P}
    (H : B.Socle) [FiniteDimensional L A] [Fintype n] [Fintype T]
    [DecidableEq n] [DecidableEq T] [Nonempty n]
    [Field F] [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]

include H in
/-- The generic real six-dimensional conclusion of §4, assuming the
face-ring regularity, reduction and graded-algebra hypotheses. -/
theorem six_rigid_real {θ : Fin 5 → V → L}
    (C : Reduction P (product L E) θ) (reg : LinearRegular (product L E) 5 θ)
    (x z : V → L) (hx : C.q x = P.ell) (g : B.Generic F (C.q z)) (nz : ∀ v, z v ≠ 0)
    (q : V → Fin 6 → ℝ) (hq : AlgebraicIndependent ℚ (fun e : V × Fin 6 => q e.1 e.2)) :
    Rigid E q :=
  generic_of_rigid (six_rigid nz H C reg x hx g) q hq

#print axioms generic_of_rigid
#print axioms six_rigid_real

end KiwiLean.P26a.RigidityMatrix
