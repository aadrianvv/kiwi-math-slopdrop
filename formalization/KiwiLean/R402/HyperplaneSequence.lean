module

public import KiwiLean.R402.ApolarPolar

@[expose] public section

/-!
# R402 §1: the exact hyperplane sequence

In positive degree j+1, the colon quotient in degree j injects by
multiplication by L, its image is the kernel of the map to the
hyperplane quotient, and that last map is onto. The only special
step is to take degree j+1 in p = Lq + t: homogeneous t stays in I,
and only degree j of q survives. We use the actual degree modules
of the polynomial quotient, as in R401.
-/

namespace KiwiLean.R402.HyperplaneSequence

open scoped BigOperators
open Module MvPolynomial
open KiwiLean.R401.ApolarTrace KiwiLean.R401.InverseSystemQuotient
open KiwiLean.R402.ApolarPolar

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K]

/-- The degree-r part of an ideal, in the homogeneous domain. -/
abbrev idealDegree (I : Ideal (MvPolynomial σ K)) (r : ℕ) : Submodule K (H σ K r) :=
  (I.restrictScalars K).comap (H σ K r).subtype

/-- The actual hyperplane ideal, with the principal ideal first to use
the usual membership formula for its supremum. -/
def cut (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) : Ideal (MvPolynomial σ K) :=
  Ideal.span {(L : MvPolynomial σ K)} ⊔ I

theorem base_le_cut (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) : I ≤ cut I L :=
  le_sup_right

/-- The degree-(j+1) extraction commutes with multiplication by L,
provided the input projection is degree j. -/
theorem component_mul_linear (L : H σ K 1) (q : MvPolynomial σ K) (j : ℕ) :
    MvPolynomial.homogeneousComponent (j+1) ((L : MvPolynomial σ K)*q) =
      (L : MvPolynomial σ K) * MvPolynomial.homogeneousComponent j q := by
  have projected :=
    DirectSum.coe_decompose_mul_of_left_mem_of_le (H σ K) (b:=q) L.property
      (by omega : 1 ≤ j+1)
  simpa only [KiwiLean.R401.InverseSystemQuotient.decompose_eq_component,
    show j+1-1=j by omega] using projected

/-- There is no constant component in a multiple of a linear form. -/
theorem component_zero_mul_linear (L : H σ K 1) (q : MvPolynomial σ K) :
    MvPolynomial.homogeneousComponent 0 ((L : MvPolynomial σ K)*q) = 0 := by
  have projected :=
    DirectSum.coe_decompose_mul_of_left_mem_of_not_le (H σ K) (b:=q) L.property
      (by omega : ¬ (1:ℕ) ≤ 0)
  simpa only [KiwiLean.R401.InverseSystemQuotient.decompose_eq_component] using projected

theorem cut_homogeneous {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    (L : H σ K 1) : (cut I L).IsHomogeneous (H σ K) := by
  intro j p hp
  rw [KiwiLean.R401.InverseSystemQuotient.decompose_eq_component]
  obtain ⟨q,t,ht,eq⟩ := (Ideal.mem_span_singleton_sup.mp hp)
  have tHere := MvPolynomial.homogeneousComponent_mem_of_mem hom ht j
  rw [← eq, map_add, mul_comm q (L : MvPolynomial σ K)]
  cases j with
  | zero =>
    rw [component_zero_mul_linear, zero_add]
    exact base_le_cut I L tHere
  | succ j =>
    rw [component_mul_linear]
    apply Ideal.mem_span_singleton_sup.mpr
    exact ⟨MvPolynomial.homogeneousComponent j q, _, tHere, by rw [mul_comm]⟩

/-- Multiplication by L as a map between consecutive homogeneous domains. -/
def degreeMul (L : H σ K 1) (j : ℕ) : H σ K j →ₗ[K] H σ K (j+1) :=
  ((LinearMap.mulLeft K (L : MvPolynomial σ K)).domRestrict (H σ K j)).codRestrict _
    (fun p => by
      have product := MvPolynomial.homogeneousSubmodule_mul 1 j
        (Submodule.mul_mem_mul L.property p.property)
      rwa [add_comm 1 j] at product)

/-- The key degreewise ideal equality: (I+(L))_(j+1) = I_(j+1) + L S_j. -/
theorem idealDegree_cut_eq_sup {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    (L : H σ K 1) (j : ℕ) :
    idealDegree (cut I L) (j+1) = idealDegree I (j+1) ⊔ (degreeMul L j).range := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,t,ht,eq⟩ := Ideal.mem_span_singleton_sup.mp hp
    have homT := MvPolynomial.homogeneousComponent_mem_of_mem hom ht (j+1)
    have projectEq := congrArg (MvPolynomial.homogeneousComponent (j+1)) eq
    rw [map_add, mul_comm q (L : MvPolynomial σ K), component_mul_linear,
      Submodule.subtype_apply, MvPolynomial.homogeneousComponent_eq_self p.property] at projectEq
    let t' : H σ K (j+1) := ⟨MvPolynomial.homogeneousComponent (j+1) t,
      MvPolynomial.homogeneousComponent_mem _ _⟩
    let q' : H σ K j := ⟨MvPolynomial.homogeneousComponent j q, MvPolynomial.homogeneousComponent_mem _ _⟩
    refine Submodule.mem_sup.mpr ⟨t', homT, degreeMul L j q', ⟨q',rfl⟩, Subtype.ext ?_⟩
    change MvPolynomial.homogeneousComponent (j+1) t +
      (L : MvPolynomial σ K)*MvPolynomial.homogeneousComponent j q = (p : MvPolynomial σ K)
    rwa [add_comm]
  · intro hp
    obtain ⟨t,ht,_,⟨q,rfl⟩,eq⟩ := Submodule.mem_sup.mp hp
    apply Ideal.mem_span_singleton_sup.mpr
    refine ⟨q,t,ht,?_⟩
    have h := congrArg Subtype.val eq
    change (t : MvPolynomial σ K) + (L : MvPolynomial σ K)*(q : MvPolynomial σ K) =
      (p : MvPolynomial σ K) at h
    rwa [mul_comm (q : MvPolynomial σ K), add_comm]

/-- Multiply a degree-j representative by L and reduce in the original quotient. -/
def mulToParent (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (j : ℕ) :
    H σ K j →ₗ[K] quotientPiece I (j+1) :=
  (idealDegree I (j+1)).mkQ.comp (degreeMul L j)

theorem mulToParent_ker (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (j : ℕ) :
    (mulToParent I L j).ker = idealDegree (colonByLinear I L) j := by
  ext p
  rw [LinearMap.mem_ker]
  change (idealDegree I (j+1)).mkQ (degreeMul L j p) = 0 ↔
    (p : MvPolynomial σ K) ∈ colonByLinear I L
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_colonByLinear]
  rfl

/-- The injection from the colon quotient into the next degree. -/
def fromColon (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (j : ℕ) :
    quotientPiece (colonByLinear I L) j →ₗ[K] quotientPiece I (j+1) :=
  (idealDegree (colonByLinear I L) j).liftQ (mulToParent I L j) (mulToParent_ker I L j).ge

theorem fromColon_on_representative (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (j : ℕ)
    (p : H σ K j) :
    fromColon I L j (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (degreeMul L j p) := rfl

theorem fromColon_injective (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (j : ℕ) :
    Function.Injective (fromColon I L j) := by
  apply LinearMap.ker_eq_bot.mp
  rw [fromColon, Submodule.ker_liftQ, mulToParent_ker, Submodule.mkQ_map_self]

/-- The onto map from the old quotient to the hyperplane quotient. -/
def toCut (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (r : ℕ) :
    quotientPiece I r →ₗ[K] quotientPiece (cut I L) r :=
  (idealDegree I r).mapQ (idealDegree (cut I L) r) LinearMap.id (by
    rw [Submodule.comap_id]
    exact fun _ hx => base_le_cut I L hx)

theorem toCut_on_representative (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (r : ℕ)
    (p : H σ K r) :
    toCut I L r (Submodule.Quotient.mk p) = Submodule.Quotient.mk p := rfl

theorem toCut_surjective (I : Ideal (MvPolynomial σ K)) (L : H σ K 1) (r : ℕ) :
    Function.Surjective (toCut I L r) := by
  intro q
  obtain ⟨p,rfl⟩ := Submodule.mkQ_surjective (idealDegree (cut I L) r) q
  exact ⟨Submodule.Quotient.mk p,rfl⟩

/-- Exactness at the middle despite any linear relations in the original quotient. -/
theorem hyperplane_exact {I : Ideal (MvPolynomial σ K)} (hom : I.IsHomogeneous (H σ K))
    (L : H σ K 1) (j : ℕ) :
    (fromColon I L j).range = (toCut I L (j+1)).ker := by
  rw [fromColon, Submodule.range_liftQ, toCut, Submodule.ker_mapQ, Submodule.comap_id,
    idealDegree_cut_eq_sup hom, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
    mulToParent, LinearMap.range_comp]

/-- The exact adjacent Hilbert sequence used at the minimal dip:
a_(j+1) = c_j + b_(j+1). -/
theorem hyperplane_hilbert [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) (L : H σ K 1) (j : ℕ) :
    finrank K (quotientPiece I (j+1)) =
      finrank K (quotientPiece (colonByLinear I L) j) +
        finrank K (quotientPiece (cut I L) (j+1)) := by
  have finiteGrade : Module.Finite K (H σ K (j+1)) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg σ K (j+1))
  have rankNullity := LinearMap.finrank_range_add_finrank_ker (toCut I L (j+1))
  rw [LinearMap.range_eq_top.mpr (toCut_surjective I L (j+1)), finrank_top,
    ← hyperplane_exact hom L j, LinearMap.finrank_range_of_inj (fromColon_injective I L j)] at rankNullity
  omega

/-- The specialization using the actual R401 apolar ideal, so the first
term on the right is the genuine apolar polar quotient. -/
theorem apolar_hyperplane_hilbert [Finite σ] {e : ℕ} (positive : 0 < e)
    (top : H σ K e →ₗ[K] K) (L : H σ K 1) (j : ℕ) :
    finrank K (quotientPiece (apolarIdeal top) (j+1)) =
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) j) +
        finrank K (quotientPiece (cut (apolarIdeal top) L) (j+1)) := by
  rw [apolarIdeal_polarTop_eq_colon positive]
  exact hyperplane_hilbert (apolarIdeal_homogeneous top) L j


/-- Enlarging the ideal cannot increase a Hilbert entry. The comparison
uses the actual quotient projection in the same homogeneous degree. -/
theorem quotientDegree_antitone [Finite σ] {I J : Ideal (MvPolynomial σ K)}
    (incl : I ≤ J) (j : ℕ) : finrank K (quotientPiece J j) ≤ finrank K (quotientPiece I j) := by
  let f : quotientPiece I j →ₗ[K] quotientPiece J j :=
    (idealDegree I j).mapQ (idealDegree J j) LinearMap.id (by
      rw [Submodule.comap_id]; exact fun _ hp => incl hp)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨p,rfl⟩ := Submodule.mkQ_surjective (idealDegree J j) y
    exact ⟨Submodule.Quotient.mk p,rfl⟩
  have finiteGrade : Module.Finite K (H σ K j) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg σ K j)
  exact LinearMap.finrank_le_finrank_of_surjective onto

/-- A strict rise survives one more hyperplane as a nonzero graded piece.
No generality assumption on that particular linear form is needed. -/
theorem cut_positive_of_strict_rise [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) (L : H σ K 1) (j : ℕ)
    (rise : finrank K (quotientPiece I j) < finrank K (quotientPiece I (j+1))) :
    0 < finrank K (quotientPiece (cut I L) (j+1)) := by
  have inclusion : I ≤ colonByLinear I L := by
    intro p hp
    exact (mem_colonByLinear I L p).mpr (I.mul_mem_left (L : MvPolynomial σ K) hp)
  have dimBound := quotientDegree_antitone inclusion j
  have exactSum := hyperplane_hilbert hom L j
  omega

/-- The actual two-linear-form quotient detected at the first rise of
the hyperplane Hilbert function in §1. -/
theorem second_cut_positive [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hom : I.IsHomogeneous (H σ K)) (L M : H σ K 1) (j : ℕ)
    (rise : finrank K (quotientPiece (cut I L) j) < finrank K (quotientPiece (cut I L) (j+1))) :
    0 < finrank K (quotientPiece (cut (cut I L) M) (j+1)) :=
  cut_positive_of_strict_rise (cut_homogeneous hom L) M j rise

end

end KiwiLean.R402.HyperplaneSequence
