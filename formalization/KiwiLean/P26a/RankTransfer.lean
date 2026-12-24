module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

public section

/-!
# Generic rank of the two consecutive maps in a complex

The rank-minor argument follows the row and column selection in
KiwiLean.R401.ConstantRankKernelSection. We use it for an arbitrary
coefficient ring and compare the ranks of both maps. This avoids
having to assume affine spanning of the specialized configuration.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.RankTransfer

open Module Matrix

variable {K L R I J H : Type*} [Field K] [Field L] [CommRing R] [Fintype I] [Fintype J]

private theorem rows (M : Matrix J I L) {d : ℕ} (h : M.rank = d) :
    ∃ r : Fin d → J, LinearIndependent L (M.row ∘ r) := by
  subst d
  obtain ⟨ι, t, ht, span, lin⟩ := exists_linearIndependent' L M.row
  have _ : Finite ι := Finite.of_injective t ht
  let _ : Fintype ι := Fintype.ofFinite ι
  have card : Fintype.card ι = M.rank := by
    rw [← finrank_span_eq_card lin, span, rank_eq_finrank_span_row]
  let e := (Fintype.equivFinOfCardEq card).symm
  exact ⟨t ∘ e, lin.comp e e.injective⟩

private theorem minor (M : Matrix J I L) :
    ∃ (r : Fin M.rank → J) (c : Fin M.rank → I), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := rows M rfl
  let B := M.submatrix r id
  have hb : LinearIndependent L B.row := hr
  have ht : Bᵀ.rank = M.rank := by rw [rank_transpose, hb.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := rows Bᵀ ht
  let C := M.submatrix r c
  have hct : LinearIndependent L Cᵀ.row := hc
  have rank : C.rank = Fintype.card (Fin M.rank) :=
    (rank_transpose C).symm.trans hct.rank_matrix
  have surj := mulVec_surjective_iff_rank_eq_card.mpr rank
  exact ⟨r, c, ((isUnit_iff_isUnit_det C).mp (mulVec_surjective_iff_isUnit.mp surj)).ne_zero⟩

/-- An injective evaluation realizes at least the rank attained by any
other evaluation, including evaluations into different fields. -/
theorem rank_le (M : Matrix J I R) (f : R →+* L) (g : R →+* K) (hg : Function.Injective g) :
    (M.map f).rank ≤ (M.map g).rank := by
  obtain ⟨r, c, pivot⟩ := minor (M.map f)
  let A := M.submatrix r c
  have det : A.det ≠ 0 := by
    change (f.mapMatrix A).det ≠ 0 at pivot
    rw [← f.map_det] at pivot
    exact fun h => pivot (by rw [h, map_zero])
  have good : ((M.map g).submatrix r c).det ≠ 0 := by
    change (g.mapMatrix A).det ≠ 0
    rw [← g.map_det]
    exact (map_ne_zero_iff g hg).mpr det
  have bound := rank_submatrix_le (M.map g) r c
  rw [rank_of_det_ne_zero good, Fintype.card_fin] at bound
  exact bound

omit [Fintype J] in
private theorem specialize [DecidableEq I] (f : R →+* L)
    (a : (I → R) →ₗ[R] (J → R)) (b : (I → L) →ₗ[L] (J → L))
    (h : ∀ x, f ∘ a x = b (f ∘ x)) :
    (LinearMap.toMatrix' a).map f = LinearMap.toMatrix' b := by
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have he : f ∘ Pi.single j (1 : R) = Pi.single j 1 := by
    funext k
    by_cases hj : k = j <;> simp [hj]
  exact (congrFun (h (Pi.single j 1)) i).trans (by rw [he])

theorem range_le (f : R →+* L) (g : R →+* K) (hg : Function.Injective g)
    (a : (I → R) →ₗ[R] (J → R)) (b : (I → L) →ₗ[L] (J → L))
    (c : (I → K) →ₗ[K] (J → K)) (hf : ∀ x, f ∘ a x = b (f ∘ x))
    (hc : ∀ x, g ∘ a x = c (g ∘ x)) :
    finrank L b.range ≤ finrank K c.range := by
  classical
  have h := rank_le (LinearMap.toMatrix' a) f g hg
  rw [specialize f a b hf, specialize g a c hc] at h
  change finrank L (Matrix.toLin' (LinearMap.toMatrix' b)).range ≤
    finrank K (Matrix.toLin' (LinearMap.toMatrix' c)).range at h
  rwa [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix'] at h


/-- Exactness at one specialization implies exactness at the generic
point of a polynomial complex. -/
theorem exact_at_generic
    (b₁ : (I → L) →ₗ[L] (J → L)) (b₂ : (J → L) →ₗ[L] (H → L))
    (c₁ : (I → K) →ₗ[K] (J → K)) (c₂ : (J → K) →ₗ[K] (H → K))
    (r₁ : finrank L b₁.range ≤ finrank K c₁.range)
    (r₂ : finrank L b₂.range ≤ finrank K c₂.range)
    (exactAt : b₂.ker ≤ b₁.range) (complex : c₁.range ≤ c₂.ker) :
    c₂.ker ≤ c₁.range := by
  have rb := b₂.finrank_range_add_finrank_ker
  have rc := c₂.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at rb rc
  have s := Submodule.finrank_mono exactAt
  have eq := Submodule.eq_of_le_of_finrank_le complex (by omega)
  exact eq.ge

#print axioms rank_le
#print axioms exact_at_generic

end KiwiLean.P26a.RankTransfer
