module

public import KiwiLean.P26a.ModTwoChains
public import KiwiLean.P26a.RankTransfer
public import Mathlib.Algebra.Field.ZMod

public section

/-!
# Exactness over fields of characteristic zero or two

Each signed incidence matrix over the integers has rank at least as
large in characteristic zero as it has modulo two. In lower degrees,
exactness modulo two and the double-boundary identity force equality
for both neighboring ranks. In particular the top cycle persists.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

/-- Fields over which the mod-two sphere hypothesis gives exactness. -/
class HomologyField (F : Type*) [Field F] : Prop where
  characteristic : CharZero F ∨ CharP F 2

instance (F : Type*) [Field F] [CharZero F] : HomologyField F :=
  ⟨Or.inl inferInstance⟩

namespace Chains

open Matrix Module

variable {V : Type*} [DecidableEq V] [Fintype V] {Δ : Complex V} {k d : ℕ}
    (o : V → ℕ) (F : Type*) [Field F] [HomologyField F]

omit [HomologyField F] in
theorem matrix_sq (inj : Function.Injective o) (Δ : Complex V) (k : ℕ) :
    matrix o F Δ k * matrix o F Δ (k+1) = 0 := by
  rw [matrix, matrix, ← Matrix.map_mul, boundary_sq o inj]
  ext i j
  simp

private theorem rank_le (Δ : Complex V) (k : ℕ) :
    (matrix o (ZMod 2) Δ k).rank ≤ (matrix o F Δ k).rank := by
  rcases HomologyField.characteristic (F := F) with z | t
  · exact RankTransfer.rank_le (boundary o Δ k) (Int.castRingHom (ZMod 2))
      (Int.castRingHom F) (Int.cast_injective (α := F))
  · let f := ZMod.castHom (dvd_refl 2) F
    have e : (matrix o (ZMod 2) Δ k).map f = matrix o F Δ k := by
      ext i j
      simp [matrix]
    have le := RankTransfer.rank_le (matrix o (ZMod 2) Δ k) (RingHom.id _) f f.injective
    rwa [e, show (matrix o (ZMod 2) Δ k).map (RingHom.id _) = matrix o (ZMod 2) Δ k
      from rfl] at le

private theorem ranks {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Field K]
    (M : Matrix I J K) (N : Matrix J H K) (sq : M * N = 0) :
    M.rank + N.rank ≤ Fintype.card J := by
  have incl : N.mulVecLin.range ≤ M.mulVecLin.ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, sq, zero_mulVec]
  have rank := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at rank
  exact (Nat.add_le_add_left (Submodule.finrank_mono incl) _).trans_eq rank

theorem rank_zero (h : Δ.SphereHomology d) (hd : 0 < d) :
    (matrix o F Δ 0).rank = Fintype.card (Face Δ 0) := by
  have rank : (matrix o (ZMod 2) Δ 0).rank = Fintype.card (Face Δ 0) := by
    rw [Matrix.rank, exact_zero o h hd, finrank_top, finrank_fintype_fun_eq_card]
  exact le_antisymm (rank_le_card_height _) (rank.symm.trans_le (rank_le o F _ _))

theorem rank_pair (inj : Function.Injective o) (h : Δ.SphereHomology d) (hk : k+1 < d) :
    (matrix o F Δ k).rank + (matrix o F Δ (k+1)).rank = Fintype.card (Face Δ (k+1)) ∧
      (matrix o (ZMod 2) Δ (k+1)).rank = (matrix o F Δ (k+1)).rank := by
  have low : Fintype.card (Face Δ (k+1)) ≤
      (matrix o (ZMod 2) Δ k).rank + (matrix o (ZMod 2) Δ (k+1)).rank := by
    have e := (matrix o (ZMod 2) Δ k).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card] at e
    exact e.symm.trans_le (Nat.add_le_add_left (Submodule.finrank_mono (exact_lower o h hk)) _)
  have high := ranks _ _ (matrix_sq o F inj Δ k)
  have r := rank_le o F Δ k
  have s := rank_le o F Δ (k+1)
  omega

theorem rank_same (inj : Function.Injective o) (h : Δ.SphereHomology d) (hk : k < d) :
    (matrix o (ZMod 2) Δ k).rank = (matrix o F Δ k).rank := by
  cases k with
  | zero =>
    rw [rank_zero o F h hk, Matrix.rank, exact_zero o h hk, finrank_top,
      finrank_fintype_fun_eq_card]
  | succ k => exact (rank_pair o F inj h hk).2

theorem top_rank (inj : Function.Injective o) (h : Δ.SphereHomology (k+1)) :
    (matrix o F Δ k).rank < Fintype.card (Face Δ (k+1)) := by
  rw [← rank_same o F inj h (Nat.lt_succ_self k)]
  obtain ⟨x,hx,ne⟩ := top_vector o h
  have nt : Nontrivial ↥(matrix o (ZMod 2) Δ k).mulVecLin.ker :=
    ⟨⟨⟨x,hx⟩,0,fun e => ne (congrArg Subtype.val e)⟩⟩
  have pos := finrank_pos (R := ZMod 2) (M := ↥(matrix o (ZMod 2) Δ k).mulVecLin.ker)
  have eq := (matrix o (ZMod 2) Δ k).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at eq
  exact (Nat.lt_add_of_pos_right pos).trans_eq eq

/-- Reduced cohomology vanishes below the top. -/
theorem cochain_exact (inj : Function.Injective o) (h : Δ.SphereHomology d) (hk : k+1 < d) :
    (matrix o F Δ (k+1))ᵀ.mulVecLin.ker = (matrix o F Δ k)ᵀ.mulVecLin.range := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
      matrix_sq o F inj, transpose_zero, zero_mulVec]
  · have eq := (matrix o F Δ (k+1))ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, ← Matrix.rank, rank_transpose] at eq
    rw [← Matrix.rank, rank_transpose]
    have pair := (rank_pair o F inj h hk).1
    omega

#print axioms top_rank
#print axioms cochain_exact

end Chains

end KiwiLean.P26a.FaceRing
