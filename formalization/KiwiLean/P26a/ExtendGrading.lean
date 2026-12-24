module

public import KiwiLean.P26a.ExtendRegular

public section

/-!
# Scalar extension of the graded algebra and its socle

Homogeneous evaluation commutes with extension of scalars. The top
degree trace remains injective and still vanishes on all lower pieces.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Extension

noncomputable section

open GradedPencil FaceRing MvPolynomial TensorProduct Module

variable {F L R T : Type*} [Field F] [Field L] [Algebra F L] [CommRing R] [Algebra F R]
    (P : Pieces F R) (ell : P.T.baseChange L)

@[expose] def pieces : Pieces L (L ⊗[F] R) where
  T := P.T.baseChange L
  R := P.R.baseChange L
  S := P.S.baseChange L
  tt x y := mul_mem (fun a ha b hb => P.tt ⟨a, ha⟩ ⟨b, hb⟩) x.property y.property
  tr x y := mul_mem (fun a ha b hb => P.tr ⟨a, ha⟩ ⟨b, hb⟩) x.property y.property
  ell := ell

variable {P}

theorem homogeneous_change (t : Basis T F P.T) (k : ℕ) :
    homogeneous (P := pieces P ell) (basis L t) k = (homogeneous t k).baseChange L := by
  let f (i : T) := (t i : R)
  let g (i : T) := (1 : L) ⊗ₜ[F] f i
  let φ : MvPolynomial T F →ₐ[F] R := aeval f
  let ψ : MvPolynomial T L →ₐ[L] (L ⊗[F] R) := aeval g
  have mapped (q : MvPolynomial T F) :
      ψ (MvPolynomial.map (algebraMap F L) q) = 1 ⊗ₜ[F] φ q := by
    rw [show ψ = aeval g from rfl, aeval_map_algebraMap]
    exact aeval_one_tmul F f q
  have eq : homogeneous (P := pieces P ell) (basis L t) k =
      (homogeneousSubmodule T L k).map ψ.toLinearMap := by
    have he : (fun i => ((basis L t i : P.T.baseChange L) : L ⊗[F] R)) = g := by
      funext i
      rw [basis_apply, includeSub_coe]
    unfold homogeneous
    exact congrArg (fun h => (homogeneousSubmodule T L k).map (aeval h).toLinearMap) he
  rw [eq]
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_homogeneousSubmodule] at hp
    change ψ p ∈ _
    rw [p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro m hm
    have deg : m.degree = k := by
      by_contra hn
      exact (mem_support_iff.mp hm) (hp.coeff_eq_zero hn)
    have mem : φ (monomial m 1) ∈ homogeneous t k :=
      ⟨monomial m 1, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ deg), rfl⟩
    have hm' := Submodule.tmul_mem_baseChange_of_mem (1 : L) mem
    rw [← mapped, map_monomial, map_one] at hm'
    simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
      (homogeneous t k).baseChange L |>.smul_mem (p.coeff m) hm'
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨MvPolynomial.map (algebraMap F L) q,
      (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp hq).map _),
      mapped q⟩

variable (L) in
@[expose] def degree (tr : R →ₗ[F] F) : L ⊗[F] R →ₗ[L] L :=
  (AlgebraTensorModule.rid F L L).toLinearMap.comp (tr.baseChange L)

theorem degree_apply (tr : R →ₗ[F] F) (a : L) (x : R) :
    degree L tr (a ⊗ₜ[F] x) = algebraMap F L (tr x) * a := by
  rw [degree, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def]

theorem lower_degree {U : Submodule F R} {tr : R →ₗ[F] F} (h : ∀ x ∈ U, tr x = 0)
    (x : L ⊗[F] R) (hx : x ∈ U.baseChange L) : degree L tr x = 0 := by
  have le : U ≤ tr.ker := fun y hy => LinearMap.mem_ker.mpr (h y hy)
  have incl := Submodule.baseChange_mono L le hx
  rw [← ker_extend, LinearMap.mem_ker] at incl
  rw [degree, LinearMap.comp_apply, incl, map_zero]

theorem top_degree {U : Submodule F R} {tr : R →ₗ[F] F} (h : ∀ x ∈ U, tr x = 0 → x = 0)
    (x : L ⊗[F] R) (hx : x ∈ U.baseChange L) (zero : degree L tr x = 0) : x = 0 := by
  have inj : Function.Injective (tr.domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    exact Subtype.ext (h a a.property (LinearMap.mem_ker.mp ha))
  have inj' : Function.Injective ((tr.domRestrict U).baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ inj
  obtain ⟨y, rfl⟩ := hx
  have eq : tr.baseChange L (U.subtype.baseChange L y) =
      (tr.domRestrict U).baseChange L y := by
    clear zero
    induction y using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  have zero' : tr.baseChange L (U.subtype.baseChange L y) = 0 := by
    apply (AlgebraTensorModule.rid F L L).injective
    rw [map_zero]
    exact zero
  have hy : y = 0 := inj' (by rw [← eq, zero', map_zero])
  rw [hy, map_zero]

#print axioms homogeneous_change
#print axioms top_degree

end
end KiwiLean.P26a.Extension
