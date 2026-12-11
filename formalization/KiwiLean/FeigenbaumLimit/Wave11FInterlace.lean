import KiwiLean.FeigenbaumLimit.Wave11FRestriction

namespace KiwiLean.Wave11F
open scoped Matrix BigOperators RealInnerProductSpace
open Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : A.IsHermitian) (t : ℝ)

def lowVectors : EuclideanSpace ℝ (Low hA t) →ₗ[ℝ] EuclideanSpace ℝ V := by
  classical
  exact hA.eigenvectorBasis.repr.symm.toLinearEquiv.toLinearMap.comp (padEuclidean (fun i => hA.eigenvalues i≤t))

theorem lowVectors_inj : Function.Injective (lowVectors hA t) := by
  classical
  unfold lowVectors
  exact hA.eigenvectorBasis.repr.symm.injective.comp (padEuclidean_inj _)

theorem lowVectors_nonpositive (z : EuclideanSpace ℝ (Low hA t)) :
    matrixQuad A (lowVectors hA t z)-t*⟪lowVectors hA t z,lowVectors hA t z⟫≤0 := by
  classical
  rw [matrixQuad_spectral hA]
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : hA.eigenvalues i≤t
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sq_nonneg _)
  · have H : hA.eigenvectorBasis.repr (lowVectors hA t z) i=0 := by
      unfold lowVectors
      simp only [LinearMap.comp_apply,LinearIsometryEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_coe,LinearIsometryEquiv.apply_symm_apply,padEuclidean_apply,dite_eq_right hi]
    simp [H]

variable (p : V → Prop) [DecidablePred p]

omit [Fintype V] [DecidableEq V] [DecidablePred p] in
theorem submatrix_hermitian (hA : A.IsHermitian) : (A.submatrix (Subtype.val : {i // p i} → V) Subtype.val).IsHermitian :=
  by
    ext i j
    exact congrFun (congrFun hA i.val) j.val

theorem principal_count_le :
    Fintype.card (Low (submatrix_hermitian p hA) t) ≤ Fintype.card (Low hA t) := by
  classical
  let B := submatrix_hermitian p hA
  let F := (padEuclidean p).comp (lowVectors B t)
  have hinj : Function.Injective F := (padEuclidean_inj _).comp (lowVectors_inj _ _)
  have hq (u : EuclideanSpace ℝ (Low B t)) : matrixQuad A (F u)-t*⟪F u,F u⟫≤0 := by
    change matrixQuad A (padEuclidean p (lowVectors B t u))-
      t*⟪padEuclidean p (lowVectors B t u),padEuclidean p (lowVectors B t u)⟫≤0
    rw [pad_quad,pad_inner]
    exact lowVectors_nonpositive B t u
  simpa only [finrank_euclideanSpace] using nonpositive_dimension_bound hA t F hinj hq

theorem principal_count_upper :
    Fintype.card (Low hA t) ≤ Fintype.card (Low (submatrix_hermitian p hA) t) +
      Fintype.card {i // ¬p i} := by
  classical
  let B := submatrix_hermitian p hA
  let F := (lowCoord B t).comp (restrictEuclidean p)
  let G := (restrictEuclidean (fun i => ¬p i))
  let Z := (F.prod G).comp (lowVectors hA t)
  have hZ : Function.Injective Z := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    by_contra hn
    let v := lowVectors hA t u
    have H : (lowCoord B t (restrictEuclidean p v), restrictEuclidean (fun i => ¬p i) v)=0 := hu
    have Hv : v≠0 := fun h => hn (lowVectors_inj hA t (by simpa only [map_zero] using h))
    have L : lowCoord B t (restrictEuclidean p v)=0 := congrArg Prod.fst H
    have R : restrictEuclidean (fun i => ¬p i) v=0 := congrArg Prod.snd H
    have Hv' : restrictEuclidean p v≠0 := by
      intro h
      apply Hv
      rw [←pad_restrict_of_zero p v (fun i hi => congrFun (congrArg (WithLp.ofLp (p:=2)) R) ⟨i,hi⟩),
        h,map_zero]
    have Hp := positive_of_lowCoord_zero B t Hv' L
    have HE : padEuclidean p (restrictEuclidean p v)=v :=
      pad_restrict_of_zero p v (fun i hi => congrFun (congrArg (WithLp.ofLp (p:=2)) R) ⟨i,hi⟩)
    have HN := lowVectors_nonpositive hA t u
    change matrixQuad A v-t*⟪v,v⟫≤0 at HN
    rw [←HE,pad_quad,pad_inner] at HN
    linarith
  simpa only [finrank_euclideanSpace,Module.finrank_prod,Module.finrank_fintype_fun_eq_card] using
    (LinearMap.finrank_le_finrank_of_injective hZ)

#print axioms principal_count_le
#print axioms principal_count_upper
end
end KiwiLean.Wave11F
