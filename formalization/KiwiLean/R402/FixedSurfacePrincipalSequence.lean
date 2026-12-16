import KiwiLean.R402.FixedSurfaceHilbert
import KiwiLean.R402.FixedSurfacePolar

/-!
# R402 §5: the actual graded principal sequence and square-map kernel

This is the higher-degree sequence for the fixed-surface equation P.
It identifies both the projected ideal kernel and the kernel of the
second P multiplication, without assuming their dimensions.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfacePrincipalSequence

open MvPolynomial Module
open R401.ApolarTrace R401.InverseSystemQuotient
open HyperplaneSequence FixedSurfaceHilbert FixedSurfacePolar FixedSurfaceContradiction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

abbrev principal {b : ℕ} (P : H σ K b) : Ideal (MvPolynomial σ K) :=
  Ideal.span {(P : MvPolynomial σ K)}

abbrev principalCut {b : ℕ} (I : Ideal (MvPolynomial σ K)) (P : H σ K b) :=
  principal P ⊔ I

/-- Multiplication by P between actual homogeneous domains. -/
def degreeShift {b : ℕ} (P : H σ K b) (j : ℕ) : H σ K j →ₗ[K] H σ K (j + b) :=
  ((LinearMap.mulLeft K (P : MvPolynomial σ K)).domRestrict (H σ K j)).codRestrict _
    (fun f => by
      have h := homogeneousSubmodule_mul b j (Submodule.mul_mem_mul P.property f.property)
      rwa [add_comm b j] at h)

/-- The cut ideal grade is the sum of the old ideal grade and the genuine image
of multiplication by P. -/
theorem idealDegree_principalCut_eq_sup {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    idealDegree (principalCut I P) (j + b) = idealDegree I (j + b) ⊔ (degreeShift P j).range := by
  have project (q : MvPolynomial σ K) :
      homogeneousComponent (j + b) ((P : MvPolynomial σ K) * q) =
        (P : MvPolynomial σ K) * homogeneousComponent j q := by
    simpa only [Nat.add_sub_cancel] using component_mul_homogeneous P q (by omega : b ≤ j + b)
  ext f
  constructor
  · intro hf
    obtain ⟨q, g, g_mem, eq⟩ := Ideal.mem_span_singleton_sup.mp hf
    have projG := homogeneousComponent_mem_of_mem hom g_mem (j + b)
    have projected := congrArg (homogeneousComponent (j + b)) eq
    rw [map_add, mul_comm q (P : MvPolynomial σ K), project, Submodule.subtype_apply,
      homogeneousComponent_eq_self f.property] at projected
    let g' : H σ K (j + b) := ⟨homogeneousComponent (j + b) g, homogeneousComponent_mem _ _⟩
    let q' : H σ K j := ⟨homogeneousComponent j q, homogeneousComponent_mem _ _⟩
    refine Submodule.mem_sup.mpr ⟨g', projG, degreeShift P j q', ⟨q', rfl⟩, Subtype.ext ?_⟩
    change homogeneousComponent (j + b) g + (P : MvPolynomial σ K) * homogeneousComponent j q =
      (f : MvPolynomial σ K)
    rwa [add_comm]
  · intro hf
    obtain ⟨g, g_mem, _, ⟨q, rfl⟩, eq⟩ := Submodule.mem_sup.mp hf
    apply Ideal.mem_span_singleton_sup.mpr
    refine ⟨q, g, g_mem, ?_⟩
    have h := congrArg Subtype.val eq
    change (g : MvPolynomial σ K) + (P : MvPolynomial σ K) * (q : MvPolynomial σ K) =
      (f : MvPolynomial σ K) at h
    rwa [mul_comm (q : MvPolynomial σ K), add_comm]

theorem idealDegree_principalCut_eq_below {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) {b r : ℕ} (P : H σ K b) (lower : r < b) :
    idealDegree (principalCut I P) r = idealDegree I r := by
  ext f
  constructor
  · intro hf
    obtain ⟨q, g, g_mem, eq⟩ := Ideal.mem_span_singleton_sup.mp hf
    have projected := congrArg (homogeneousComponent r) eq
    rw [map_add, mul_comm q (P : MvPolynomial σ K), component_mul_homogeneous_zero P q lower,
      zero_add, Submodule.subtype_apply, homogeneousComponent_eq_self f.property] at projected
    change (f : MvPolynomial σ K) ∈ I
    rw [← projected]
    exact homogeneousComponent_mem_of_mem hom g_mem r
  · exact fun hf => Ideal.mem_span_singleton_sup.mpr ⟨0, f, hf, by simp⟩

def projectDegree {I J : Ideal (MvPolynomial σ K)} (incl : I ≤ J) (r : ℕ) :
    quotientPiece I r →ₗ[K] quotientPiece J r :=
  (idealDegree I r).mapQ (idealDegree J r) LinearMap.id (by
    rw [Submodule.comap_id]
    exact fun _ hf => incl hf)

theorem projectDegree_on_representative {I J : Ideal (MvPolynomial σ K)} (incl : I ≤ J) (r : ℕ)
    (f : H σ K r) : projectDegree incl r (Submodule.Quotient.mk f) = Submodule.Quotient.mk f := rfl

theorem projectDegree_surjective {I J : Ideal (MvPolynomial σ K)} (incl : I ≤ J) (r : ℕ) :
    Function.Surjective (projectDegree incl r) := by
  intro q
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (idealDegree J r) q
  exact ⟨Submodule.Quotient.mk f, rfl⟩

def mulRepresentative (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    H σ K j →ₗ[K] quotientPiece I (j + b) :=
  (idealDegree I (j + b)).mkQ.comp (degreeShift P j)

theorem mulRepresentative_ker (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    (mulRepresentative I P j).ker = idealDegree (colonBy I P) j := by
  ext f
  rw [LinearMap.mem_ker]
  change (idealDegree I (j + b)).mkQ (degreeShift P j f) = 0 ↔
    (f : MvPolynomial σ K) ∈ colonBy I P
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_colonBy]
  rfl

/-- Injection from the colon quotient, induced by multiplication by the genuine P. -/
def fromPrincipalColon (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    quotientPiece (colonBy I P) j →ₗ[K] quotientPiece I (j + b) :=
  (idealDegree (colonBy I P) j).liftQ (mulRepresentative I P j) (mulRepresentative_ker I P j).ge

theorem fromPrincipalColon_injective (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    Function.Injective (fromPrincipalColon I P j) := by
  apply LinearMap.ker_eq_bot.mp
  rw [fromPrincipalColon, Submodule.ker_liftQ, mulRepresentative_ker, Submodule.mkQ_map_self]

def toPrincipalCut (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (r : ℕ) :
    quotientPiece I r →ₗ[K] quotientPiece (principalCut I P) r :=
  projectDegree le_sup_right r

theorem principal_exact {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    {b : ℕ} (P : H σ K b) (j : ℕ) :
    (fromPrincipalColon I P j).range = (toPrincipalCut I P (j + b)).ker := by
  rw [fromPrincipalColon, Submodule.range_liftQ, toPrincipalCut, projectDegree,
    Submodule.ker_mapQ, Submodule.comap_id, idealDegree_principalCut_eq_sup hom,
    Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, mulRepresentative, LinearMap.range_comp]

/-- The principal-cut Hilbert equality for any homogeneous degree and any homogeneous I. -/
theorem principal_cut_hilbert [Finite σ] {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    {b : ℕ} (P : H σ K b) (j : ℕ) :
    finrank K (quotientPiece I (j + b)) =
      finrank K (quotientPiece (colonBy I P) j) + finrank K (quotientPiece (principalCut I P) (j + b)) := by
  let _ : Module.Finite K (H σ K (j + b)) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K _)
  have rank := (toPrincipalCut I P (j + b)).finrank_range_add_finrank_ker
  have onto : Function.Surjective (toPrincipalCut I P (j + b)) :=
    projectDegree_surjective (show I ≤ principalCut I P from le_sup_right) (j + b)
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, ← principal_exact hom P j,
    LinearMap.finrank_range_of_inj (fromPrincipalColon_injective I P j)] at rank
  omega

/-- Multiplication by P on the actual homogeneous quotient, with no artificial identification. -/
def mulOnQuotient (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    quotientPiece I j →ₗ[K] quotientPiece I (j + b) :=
  (idealDegree I j).mapQ (idealDegree I (j + b)) (degreeShift P j)
    (fun _ hf => I.mul_mem_left (P : MvPolynomial σ K) hf)

theorem le_colonBy (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) : I ≤ colonBy I P :=
  fun f hf => (mem_colonBy I P f).mpr (I.mul_mem_left _ hf)

def toDoubleColon (I : Ideal (MvPolynomial σ K)) {b : ℕ} (P : H σ K b) (j : ℕ) :
    quotientPiece (colonBy I P) j →ₗ[K] quotientPiece (colonBy (colonBy I P) P) j :=
  projectDegree (le_colonBy (colonBy I P) P) j

/-- The kernel of applying P twice is exactly the kernel of the actual projection
from the single colon quotient to the double colon quotient. -/
theorem ker_mul_fromColon_eq_doubleColon (I : Ideal (MvPolynomial σ K)) {b : ℕ}
    (P : H σ K b) (j : ℕ) :
    ((mulOnQuotient I P (j + b)).comp (fromPrincipalColon I P j)).ker = (toDoubleColon I P j).ker := by
  ext f
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (idealDegree (colonBy I P) j) f
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  change (Submodule.Quotient.mk (p := idealDegree I (j + b + b)) (degreeShift P (j + b) (degreeShift P j u))) =
      0 ↔ Submodule.Quotient.mk (p := idealDegree (colonBy (colonBy I P) P) j) u = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  change (P : MvPolynomial σ K) * (P * u) ∈ I ↔ (u : MvPolynomial σ K) ∈ colonBy (colonBy I P) P
  rw [mem_colonBy, mem_colonBy]

theorem square_kernel_finrank [Finite σ] (I : Ideal (MvPolynomial σ K)) {b : ℕ}
    (P : H σ K b) (j : ℕ) :
    finrank K (((mulOnQuotient I P (j + b)).comp (fromPrincipalColon I P j)).ker) =
      finrank K (quotientPiece (colonBy I P) j) - finrank K (quotientPiece (colonBy (colonBy I P) P) j) := by
  let _ : Module.Finite K (H σ K j) := Module.Finite.of_fg (homogeneousSubmodule_fg σ K _)
  rw [ker_mul_fromColon_eq_doubleColon]
  have rank := (toDoubleColon I P j).finrank_range_add_finrank_ker
  have onto : Function.Surjective (toDoubleColon I P j) :=
    projectDegree_surjective (le_colonBy (colonBy I P) P) j
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at rank
  omega

end

end KiwiLean.R402.FixedSurfacePrincipalSequence
