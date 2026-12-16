module

public import KiwiLean.R402.MinimalDip
public import KiwiLean.R402.SquareZeroSpan

@[expose] public section

/-!
# R402 §1: the real double-cut functional is a common-kernel vector

A nonzero homogeneous piece of the two-hyperplane quotient gives a
nonzero linear functional on the corresponding piece of the original
apolar algebra, via the actual quotient map. The complementary
perfect trace represents it by a nonzero element of grade s. Testing
the quotient functional on both linear forms times a polynomial
shows those forms kill the selected element.

This bridges the already checked Hilbert argument and the upcoming
chart matrix. It does not assume a generic rational selection.
-/

namespace KiwiLean.R402.ApolarDoubleCutKernel

open Module MvPolynomial
open KiwiLean.R401.PencilCost KiwiLean.R401.PencilNecessity
open KiwiLean.R401.ApolarTrace KiwiLean.R401.ApolarAlgebra KiwiLean.R401.InverseSystemQuotient
open KiwiLean.R402.HyperplaneSequence KiwiLean.R402.SquareZeroSpan

noncomputable section

variable {K σ : Type*} [Field K]

/-- The actual evaluation on grade r of a homogeneous
representative in the polynomial presentation. -/
def gradeOfRepresentative {d : ℕ} (top : H σ K d →ₗ[K] K) (r : ℕ) :
    H σ K r →ₗ[K] grade top r :=
  ((quotientMap top).toLinearMap.domRestrict (H σ K r)).codRestrict (grade top r)
    (fun p => ⟨p.val,p.property,rfl⟩)

theorem gradeOfRepresentative_surjective {d : ℕ} (top : H σ K d →ₗ[K] K) (r : ℕ) :
    Function.Surjective (gradeOfRepresentative top r) := by
  intro u
  obtain ⟨p,hp,eq⟩ := u.property
  exact ⟨⟨p,hp⟩,Subtype.ext eq⟩

/-- The map to a further homogeneous quotient contains the original
apolar kernel. -/
theorem gradeOfRepresentative_ker_le {d : ℕ} (top : H σ K d →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (incl : apolarIdeal top ≤ I) (r : ℕ) :
    (gradeOfRepresentative top r).ker ≤ (idealDegree I r).mkQ.ker := by
  intro p hp
  rw [LinearMap.mem_ker,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change p.val ∈ I
  apply incl
  exact (quotientMap_zero_iff top p.val).mp
    (congrArg Subtype.val (LinearMap.mem_ker.mp hp))

/-- The actual homogeneous quotient map from an apolar grade to a
further quotient of the same polynomial presentation. -/
def gradeToQuotient {d : ℕ} (top : H σ K d →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (incl : apolarIdeal top ≤ I) (r : ℕ) :
    grade top r →ₗ[K] quotientPiece I r :=
  (gradeOfRepresentative top r).liftOfSurjective (gradeOfRepresentative_surjective top r)
    ⟨(idealDegree I r).mkQ,gradeOfRepresentative_ker_le top I incl r⟩

theorem gradeToQuotient_on_representative {d : ℕ} (top : H σ K d →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (incl : apolarIdeal top ≤ I) (r : ℕ) (p : H σ K r) :
    gradeToQuotient top I incl r (gradeOfRepresentative top r p) = Submodule.Quotient.mk p :=
  LinearMap.equivOfSurjective_apply _ _

theorem gradeToQuotient_surjective {d : ℕ} (top : H σ K d →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (incl : apolarIdeal top ≤ I) (r : ℕ) :
    Function.Surjective (gradeToQuotient top I incl r) := by
  intro x
  obtain ⟨p,rfl⟩ := Submodule.mkQ_surjective (idealDegree I r) x
  exact ⟨gradeOfRepresentative top r p,gradeToQuotient_on_representative top I incl r p⟩

/-- The complementary perfect trace is an onto map to the dual in
the precise grado needed for the R402 identification. -/
theorem tracePairing_surjective [Finite σ] {d s : ℕ}
    (top : H σ K d →ₗ[K] K) (inside : s≤d) :
    Function.Surjective ((traceDual (grade top (d-s)) (trace top)).domRestrict (grade top s)) := by
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  let pairing := (traceDual (grade top (d-s)) (trace top)).domRestrict (grade top s)
  have injective : Function.Injective pairing :=
    fun u v same => Subtype.ext (pairing_perfect top s u.property v.property same)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj injective,Subspace.dual_finrank_eq,grade_symmetry top inside]

/-- A nonzero second cut yields an actual nonzero element in the
common multiplication kernel on the complementary grade. -/
theorem exists_nonzero_common_kernel [Finite σ] {d s : ℕ}
    (top : H σ K d →ₗ[K] K) (topNonzero : top≠0) (inside : s+1≤d)
    (L M : H σ K 1)
    (positive : 0 < finrank K (quotientPiece (cut (cut (apolarIdeal top) L) M) (d-s))) :
    ∃ u : grade top s, u ≠ 0 ∧
      u.val * quotientMap top L.val = 0 ∧ u.val * quotientMap top M.val = 0 := by
  classical
  let I := apolarIdeal top
  let J := cut (cut I L) M
  let k := d-s
  have incl : I≤J := (base_le_cut I L).trans (base_le_cut (cut I L) M)
  let onto := gradeToQuotient top J incl k
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  let _ : FiniteDimensional K (quotientPiece J k) :=
    Module.Finite.of_surjective onto (gradeToQuotient_surjective top J incl k)
  let _ : Nontrivial (quotientPiece J k) := Module.finrank_pos_iff.mp positive
  obtain ⟨x,xNonzero⟩ := exists_ne (0 : quotientPiece J k)
  obtain ⟨φ,φAt⟩ := Module.Projective.exists_dual_ne_zero K xNonzero
  let φOld : Module.Dual K (grade top k) := φ.comp onto
  have φOldNonzero : φOld≠0 := by
    intro zero
    obtain ⟨p,hp⟩ := gradeToQuotient_surjective top J incl k x
    apply φAt
    have equality : φOld p = 0 := DFunLike.congr_fun zero p
    change φ (gradeToQuotient top J incl k p)=0 at equality
    rwa [hp] at equality
  obtain ⟨u,trace_eq⟩ := tracePairing_surjective top (by omega : s≤d) φOld
  have uNonzero : u≠0 := by
    intro zero
    apply φOldNonzero
    rw [← trace_eq,zero,map_zero]
  have kills (N : H σ K 1) (inJ : N.val∈J) : u.val*quotientMap top N.val=0 := by
    let S := gradedSource top topNonzero
    have one : quotientMap top N.val ∈ S.piece 1 := ⟨N.val,N.property,rfl⟩
    have traceTest : ∀ q ∈ S.piece (d-(s+1)),
        S.trace (u.val * (quotientMap top N.val*q)) = 0 := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := hq
      let test : H σ K k := ⟨N.val*p,by
        have h := IsHomogeneous.mul N.property hp
        change (N.val*p).IsHomogeneous k
        rwa [show 1+(d-(s+1))=k by dsimp [k]; omega] at h⟩
      have dead : onto (gradeOfRepresentative top k test) = 0 := by
        rw [gradeToQuotient_on_representative,Submodule.Quotient.mk_eq_zero]
        change N.val*p ∈ J
        rw [mul_comm]
        exact J.mul_mem_left p inJ
      have value := DFunLike.congr_fun trace_eq (gradeOfRepresentative top k test)
      change trace top (u.val*quotientMap top (N.val*p)) =
        φ (onto (gradeOfRepresentative top k test)) at value
      rw [dead,map_zero,map_mul (quotientMap top)] at value
      exact value
    have member := linearForm_kills_of_trace_test S one u.property inside traceTest
    exact LinearMap.mem_ker.mp member.2
  have firstIn : L.val ∈ J :=
    base_le_cut (cut I L) M ((show Ideal.span {L.val} ≤ cut I L from le_sup_left)
      (Ideal.subset_span (Set.mem_singleton L.val)))
  have secondIn : M.val ∈ J :=
    (show Ideal.span {M.val} ≤ J from le_sup_left) (Ideal.subset_span (Set.mem_singleton M.val))
  exact ⟨u,uNonzero,kills L firstIn,kills M secondIn⟩

end

end KiwiLean.R402.ApolarDoubleCutKernel
