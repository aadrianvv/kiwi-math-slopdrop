import KiwiLean.R402.FixedSurfacePrincipalSequence

/-!
# R402 §5: actual image and colon-kernel budgets

The image of J in S/(P) is the kernel of projection to S/J. At the
other end the part of E lost on projecting to A/PA lies in the image
from I:P, where the second P multiplication detects the double colon.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceRankBudget

open Module MvPolynomial
open R401.ApolarTrace R401.InverseSystemQuotient
open HyperplaneSequence FixedSurfaceHilbert FixedSurfacePolar FixedSurfacePrincipalSequence
open FixedSurfaceContradiction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

/-- Image of the genuine degree piece J_r in the degree-r quotient by I. -/
def imageIdeal (I J : Ideal (MvPolynomial σ K)) (r : ℕ) : Submodule K (quotientPiece I r) :=
  (idealDegree J r).map (idealDegree I r).mkQ

theorem imageIdeal_project {I I' : Ideal (MvPolynomial σ K)} (incl : I ≤ I')
    (J : Ideal (MvPolynomial σ K)) (r : ℕ) :
    (imageIdeal I J r).map (projectDegree incl r) = imageIdeal I' J r := by
  unfold imageIdeal
  rw [← Submodule.map_comp]
  have comp : (projectDegree incl r).comp (idealDegree I r).mkQ = (idealDegree I' r).mkQ := by
    ext f
    rfl
  rw [comp]

theorem projectDegree_ker_eq_imageIdeal {I J : Ideal (MvPolynomial σ K)} (incl : I ≤ J) (r : ℕ) :
    (projectDegree incl r).ker = imageIdeal I J r := by
  rw [projectDegree, Submodule.ker_mapQ, Submodule.comap_id, imageIdeal]

/-- Eq.(12), using the real projection S/(P) → S/J and actual rank of its image ideal. -/
theorem lower_budget_from_actual_image [Finite σ] (coords : σ ≃ Fin 4)
    {b : ℕ} (P : H σ K b) (nonzero : (P : MvPolynomial σ K) ≠ 0)
    {J : Ideal (MvPolynomial σ K)} (P_in_J : principal P ≤ J) (r C : ℕ)
    (image_bound : finrank K (imageIdeal (principal P) J r) ≤ C) :
    hypersurfaceHF b r ≤ finrank K (quotientPiece J r) + C := by
  let _ : Module.Finite K (H σ K r) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K r)
  have h := (projectDegree P_in_J r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (projectDegree_surjective P_in_J r), finrank_top,
    projectDegree_ker_eq_imageIdeal, principalHilbert_four coords P nonzero] at h
  omega

/-- The image of E in A/PA is bounded by the image of J in S/(P); the latter maps onto
the image of J in A/PA. -/
theorem projected_subspace_bound [Finite σ] {I J : Ideal (MvPolynomial σ K)}
    {b : ℕ} (P : H σ K b) {r C : ℕ} {E : Submodule K (quotientPiece I r)}
    (E_in_J : E ≤ imageIdeal I J r)
    (image_bound : finrank K (imageIdeal (principal P) J r) ≤ C) :
    finrank K ((toPrincipalCut I P r).domRestrict E).range ≤ C := by
  let _ : Module.Finite K (H σ K r) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K r)
  have small :
      ((toPrincipalCut I P r).domRestrict E).range ≤ imageIdeal (principalCut I P) J r := by
    rw [LinearMap.range_domRestrict, toPrincipalCut, ← imageIdeal_project le_sup_right J r]
    exact Submodule.map_mono E_in_J
  have large :
      finrank K (imageIdeal (principalCut I P) J r) ≤ finrank K (imageIdeal (principal P) J r) := by
    rw [← imageIdeal_project (show principal P ≤ principalCut I P from le_sup_left) J r,
      ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_le _
  exact ((Submodule.finrank_mono small).trans large).trans image_bound

theorem colonBy_homogeneous {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    {b : ℕ} (P : H σ K b) : (colonBy I P).IsHomogeneous (H σ K) := by
  intro j f hf
  rw [decompose_eq_component, mem_colonBy]
  have h := homogeneousComponent_mem_of_mem hom ((mem_colonBy I P f).mp hf) (j + b)
  rw [component_mul_homogeneous P f (by omega : b ≤ j + b), Nat.add_sub_cancel] at h
  exact h

/-- The actual kernel on A'_j fits in N(j), using the smaller-socle comparison
in the double colon and the graded principal sequence. -/
theorem square_kernel_le_hypersurfaceHF [Finite σ] (coords : σ ≃ Fin 4)
    {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K)) {b j : ℕ} (P : H σ K b)
    (nonzero : (P : MvPolynomial σ K) ≠ 0)
    (doubleMono : (if b ≤ j then finrank K (quotientPiece (colonBy (colonBy I P) P) (j - b)) else 0)
      ≤ finrank K (quotientPiece (colonBy (colonBy I P) P) j)) :
    finrank K (((mulOnQuotient I P (j + b)).comp (fromPrincipalColon I P j)).ker) ≤
      hypersurfaceHF b j := by
  have quotientBound := quotientDegree_antitone
    (show principal P ≤ principalCut (colonBy I P) P from le_sup_left) j
  rw [principalHilbert_four coords P nonzero] at quotientBound
  rw [square_kernel_finrank]
  by_cases enough : b ≤ j
  · rw [ite_eq_left enough] at doubleMono
    have exactRank := principal_cut_hilbert (colonBy_homogeneous hom P) P (j - b)
    rw [Nat.sub_add_cancel enough] at exactRank
    omega
  · have same : finrank K (quotientPiece (principalCut (colonBy I P) P) j) =
        finrank K (quotientPiece (colonBy I P) j) := by
      change finrank K ((H σ K j) ⧸ idealDegree (principalCut (colonBy I P) P) j) = _
      rw [idealDegree_principalCut_eq_below (colonBy_homogeneous hom P) P (lt_of_not_ge enough)]
    rw [same] at quotientBound
    exact (Nat.sub_le _ _).trans quotientBound

/-- Transfer a projection kernel on E through the range identification to the
kernel of the second multiplication on the genuine colon domain. -/
theorem projected_kernel_le_colon_kernel [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) {b j : ℕ} (P : H σ K b)
    (E : Submodule K (quotientPiece I (j + b)))
    (killed : E ≤ (mulOnQuotient I P (j + b)).ker) :
    finrank K ((toPrincipalCut I P (j + b)).domRestrict E).ker ≤
      finrank K (((mulOnQuotient I P (j + b)).comp (fromPrincipalColon I P j)).ker) := by
  let _ : Module.Finite K (H σ K j) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K j)
  let fromC := fromPrincipalColon I P j
  let q := (toPrincipalCut I P (j + b)).domRestrict E
  let incl := E.subtype.comp q.ker.subtype
  let intoRange : q.ker →ₗ[K] fromC.range := incl.codRestrict _ (fun v => by
    rw [show fromC.range = (toPrincipalCut I P (j + b)).ker from principal_exact hom P j]
    exact v.property)
  let iso := LinearEquiv.ofInjective fromC (fromPrincipalColon_injective I P j)
  let intoKernel : q.ker →ₗ[K] ((mulOnQuotient I P (j + b)).comp fromC).ker :=
    (iso.symm.toLinearMap.comp intoRange).codRestrict _ (fun v => by
      have rep : fromC (iso.symm (intoRange v)) = (intoRange v).val :=
        congrArg Subtype.val (iso.apply_symm_apply (intoRange v))
      rw [LinearMap.mem_ker]
      change mulOnQuotient I P (j + b) (fromC (iso.symm (intoRange v))) = 0
      rw [rep]
      exact killed v.val.property)
  have injective : Function.Injective intoKernel := by
    intro v w eq
    apply Subtype.ext
    apply Subtype.ext
    have same : intoRange v = intoRange w := iso.symm.injective (congrArg Subtype.val eq)
    exact congrArg (fun u : fromC.range => u.val) same
  exact intoKernel.finrank_le_finrank_of_injective injective

/-- Exact upper estimate above deg P: projected image plus the true colon-kernel budget. -/
theorem upper_budget_from_actual_image_and_colon [Finite σ] (coords : σ ≃ Fin 4)
    {I J : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K)) {b j : ℕ}
    (P : H σ K b) (nonzero : (P : MvPolynomial σ K) ≠ 0)
    (E : Submodule K (quotientPiece I (j + b))) (C : ℕ)
    (E_in_J : E ≤ imageIdeal I J (j + b))
    (killed : E ≤ (mulOnQuotient I P (j + b)).ker)
    (image_bound : finrank K (imageIdeal (principal P) J (j + b)) ≤ C)
    (doubleMono : (if b ≤ j then finrank K (quotientPiece (colonBy (colonBy I P) P) (j - b)) else 0)
      ≤ finrank K (quotientPiece (colonBy (colonBy I P) P) j)) :
    finrank K E ≤ C + hypersurfaceHF b j := by
  let _ : Module.Finite K (H σ K (j + b)) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K _)
  have images := projected_subspace_bound P E_in_J image_bound
  have kernels := (projected_kernel_le_colon_kernel hom P E killed).trans
    (square_kernel_le_hypersurfaceHF coords hom P nonzero doubleMono)
  have exactRank := ((toPrincipalCut I P (j + b)).domRestrict E).finrank_range_add_finrank_ker
  omega

/-- Exact upper estimate below deg P: the same projection is injective, so there is
no colon-kernel term (the j<0 branch in the manuscript). -/
theorem upper_budget_below_principal_degree [Finite σ] {I J : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) {b r : ℕ} (P : H σ K b) (lower : r < b)
    (E : Submodule K (quotientPiece I r)) (C : ℕ) (E_in_J : E ≤ imageIdeal I J r)
    (image_bound : finrank K (imageIdeal (principal P) J r) ≤ C) : finrank K E ≤ C := by
  have images := projected_subspace_bound P E_in_J image_bound
  have noKernel : (toPrincipalCut I P r).ker = ⊥ := by
    rw [toPrincipalCut, projectDegree_ker_eq_imageIdeal, imageIdeal,
      idealDegree_principalCut_eq_below hom P lower, Submodule.mkQ_map_self]
  have injective : Function.Injective ((toPrincipalCut I P r).domRestrict E) := by
    exact (LinearMap.ker_eq_bot.mp noKernel).comp E.injective_subtype
  rwa [LinearMap.finrank_range_of_inj injective] at images


/-- The entire fixed-surface budget contradiction for nonnegative source grade j:
Eq.(11)'s two displayed image bounds plus the actual selected span and smaller-socle
comparison imply False. The ranks h_k=dim E and P·E=0 remain explicit. -/
theorem contradiction_from_actual_fixed_surface_images [Finite σ] (coords : σ ≃ Fin 4)
    {I J : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    {b k j : ℕ} (P : H σ K b) (nonzero : (P : MvPolynomial σ K) ≠ 0)
    (positive : 0 < b) (small : 4 * b < k + 2) (lowerIndex : j ≤ k - b - 2)
    (P_in_J : principal P ≤ J) (E : Submodule K (quotientPiece I (j + b)))
    (rank_identity : finrank K (quotientPiece J k) = finrank K E)
    (E_in_J : E ≤ imageIdeal I J (j + b))
    (killed : E ≤ (mulOnQuotient I P (j + b)).ker)
    (upperImage : finrank K (imageIdeal (principal P) J (j + b)) ≤ (b + 1).choose 3)
    (lowerImage : finrank K (imageIdeal (principal P) J k) ≤ (b + 1).choose 3)
    (doubleMono : (if b ≤ j then finrank K (quotientPiece (colonBy (colonBy I P) P) (j - b)) else 0)
      ≤ finrank K (quotientPiece (colonBy (colonBy I P) P) j)) : False := by
  have lower := lower_budget_from_actual_image coords P nonzero P_in_J k ((b + 1).choose 3) lowerImage
  rw [rank_identity] at lower
  have upper := upper_budget_from_actual_image_and_colon coords hom P nonzero E ((b + 1).choose 3)
    E_in_J killed upperImage doubleMono
  exact contradiction_fixed_surface_budgets positive small lowerIndex lower upper

/-- The actual fixed-surface contradiction in the branch below deg P, where the
projection kernel is zero and no double-colon comparison is needed. -/
theorem contradiction_from_actual_fixed_surface_images_below [Finite σ] (coords : σ ≃ Fin 4)
    {I J : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    {b k r : ℕ} (P : H σ K b) (nonzero : (P : MvPolynomial σ K) ≠ 0)
    (positive : 0 < b) (small : 4 * b < k + 2) (below : r < b)
    (P_in_J : principal P ≤ J) (E : Submodule K (quotientPiece I r))
    (rank_identity : finrank K (quotientPiece J k) = finrank K E)
    (E_in_J : E ≤ imageIdeal I J r)
    (upperImage : finrank K (imageIdeal (principal P) J r) ≤ (b + 1).choose 3)
    (lowerImage : finrank K (imageIdeal (principal P) J k) ≤ (b + 1).choose 3) : False := by
  have lower := lower_budget_from_actual_image coords P nonzero P_in_J k ((b + 1).choose 3) lowerImage
  rw [rank_identity] at lower
  have upper := upper_budget_below_principal_degree hom P below E ((b + 1).choose 3) E_in_J upperImage
  exact contradiction_fixed_surface_budgets positive small (Nat.zero_le _) lower
    (upper.trans (Nat.le_add_right _ _))

end

end KiwiLean.R402.FixedSurfaceRankBudget
