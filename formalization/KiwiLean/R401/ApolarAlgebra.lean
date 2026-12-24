module

public import KiwiLean.R401.ApolarTrace
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# R401: the finite standard graded apolar algebra and perfect trace

The actual quotient ring by the homogeneous trace annihilator has no
pieces beyond d, is generated in degree one, and has the complementary
perfect pairing. A nonzero top trace makes its degree-d piece
one-dimensional.
-/

namespace KiwiLean.R401.ApolarAlgebra

open scoped BigOperators
open Module MvPolynomial ApolarTrace PencilNecessity

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] {d : ℕ}

/-- The literal quotient ring of constant-coefficient operators. -/
abbrev AlgebraOf (top : H σ K d →ₗ[K] K) := MvPolynomial σ K ⧸ apolarIdeal top

def quotientMap (top : H σ K d →ₗ[K] K) : MvPolynomial σ K →ₐ[K] AlgebraOf top :=
  Ideal.Quotient.mkₐ K (apolarIdeal top)

def grade (top : H σ K d →ₗ[K] K) (r : ℕ) : Submodule K (AlgebraOf top) :=
  (H σ K r).map (quotientMap top).toLinearMap

theorem quotientMap_zero_iff (top : H σ K d →ₗ[K] K) (p : MvPolynomial σ K) :
    quotientMap top p = 0 ↔ p ∈ apolarIdeal top :=
  Ideal.Quotient.eq_zero_iff_mem

theorem grade_finrank (top : H σ K d →ₗ[K] K) (r : ℕ) :
    finrank K (grade top r) = finrank K (InverseSystemQuotient.quotientPiece (apolarIdeal top) r) := by
  let f := (quotientMap top).toLinearMap.domRestrict (H σ K r)
  have ran : f.range = grade top r := LinearMap.range_domRestrict _ _
  have ker : f.ker = ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype := by
    ext p
    rw [LinearMap.mem_ker]
    exact quotientMap_zero_iff top p
  have rank := f.quotKerEquivRange.finrank_eq
  rw [ran, ker] at rank
  exact rank.symm

theorem grade_mul (top : H σ K d →ₗ[K] K) (r s : ℕ) :
    grade top r * grade top s ≤ grade top (r+s) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact ⟨p*q, MvPolynomial.homogeneousSubmodule_mul r s (Submodule.mul_mem_mul hp hq), map_mul (quotientMap top) p q⟩

theorem grade_generated (top : H σ K d →ₗ[K] K) (r : ℕ) :
    grade top 1 ^ r = grade top r := by
  unfold grade
  rw [← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow]

theorem grade_above (top : H σ K d →ₗ[K] K) {r : ℕ} (above : d<r) : grade top r = ⊥ := by
  apply le_antisymm ?_ bot_le
  rintro _ ⟨p,hp,rfl⟩
  exact (Submodule.mem_bot K).mpr
    ((quotientMap_zero_iff top p).mpr (homogeneous_above_mem_apolar top hp above))

/-- The pushed down trace is well-defined, since taking the product
with 1 is among the annihilator-ideal tests. -/
def trace (top : H σ K d →ₗ[K] K) : AlgebraOf top →ₗ[K] K :=
  ((apolarIdeal top).restrictScalars K).liftQ (extendTop top)
    (by
      intro p hp
      apply LinearMap.mem_ker.mpr
      have h : p ∈ apolarIdeal top := hp
      have vanish := h (1 : MvPolynomial σ K)
      rwa [mul_one] at vanish)

@[simp] theorem trace_quotientMap (top : H σ K d →ₗ[K] K) (p : MvPolynomial σ K) :
    trace top (quotientMap top p) = extendTop top p := rfl

theorem extendTop_at_top (top : H σ K d →ₗ[K] K) (p : H σ K d) :
    extendTop top p = top p := by
  apply congrArg top
  apply Subtype.ext
  exact MvPolynomial.homogeneousComponent_eq_self p.property

theorem pairing_perfect (top : H σ K d →ₗ[K] K) (r : ℕ) :
    Set.InjOn (PencilCost.traceDual (grade top (d-r)) (trace top)) (grade top r : Set (AlgebraOf top)) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ same
  have annihilates : p-q ∈ apolarIdeal top := by
    apply (apolar_mem_iff_complement top (Submodule.sub_mem _ hp hq)).mpr
    intro z
    let z' : grade top (d-r) := ⟨quotientMap top z,⟨z,z.property,rfl⟩⟩
    have eq := DFunLike.congr_fun same z'
    change trace top (quotientMap top p * quotientMap top z) =
      trace top (quotientMap top q * quotientMap top z) at eq
    rw [← map_mul, ← map_mul, trace_quotientMap, trace_quotientMap] at eq
    rw [sub_mul, map_sub, eq, sub_self]
  have dead := (quotientMap_zero_iff top _).mpr annihilates
  rw [map_sub, sub_eq_zero] at dead
  exact dead

theorem top_ker (top : H σ K d →ₗ[K] K) :
    top.ker = ((apolarIdeal top).restrictScalars K).comap (H σ K d).subtype := by
  ext p
  rw [LinearMap.mem_ker]
  change top p = 0 ↔ (p : MvPolynomial σ K) ∈ apolarIdeal top
  rw [apolar_mem_iff_complement top p.property, Nat.sub_self]
  constructor
  · intro zero q
    have constant : (q : MvPolynomial σ K) = MvPolynomial.C ((q : MvPolynomial σ K).coeff 0) := by
      calc
        _ = MvPolynomial.homogeneousComponent 0 (q : MvPolynomial σ K) :=
          (MvPolynomial.homogeneousComponent_eq_self q.property).symm
        _ = _ := MvPolynomial.homogeneousComponent_zero _
    rw [constant, ← MvPolynomial.algebraMap_eq, mul_comm, ← Algebra.smul_def, map_smul]
    rw [extendTop_at_top top p, zero, smul_zero]
  · intro all
    let one : H σ K 0 := ⟨1, SetLike.GradedOne.one_mem⟩
    have h := all one
    change extendTop top ((p : MvPolynomial σ K)*1)=0 at h
    rw [mul_one, extendTop_at_top top p] at h
    exact h

theorem grade_top_dimension (top : H σ K d →ₗ[K] K) (nonzero : top ≠ 0) :
    finrank K (grade top d) = 1 := by
  have possible : ∃ p, top p ≠ 0 := by
    by_contra! none
    apply nonzero
    exact LinearMap.ext none
  obtain ⟨p,nz⟩ := possible
  have onto : Function.Surjective top := by
    intro c
    refine ⟨(c/top p) • p,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nz]
  have dim := (top.quotKerEquivOfSurjective onto).finrank_eq
  rw [top_ker, finrank_self] at dim
  rwa [grade_finrank]

theorem algebra_finite [Finite σ] (top : H σ K d →ₗ[K] K) : Module.Finite K (AlgebraOf top) := by
  let V := ⨆ r ∈ Finset.range (d+1), grade top r
  have fg : V.FG :=
    Submodule.fg_biSup _ _ (fun r _ => (MvPolynomial.homogeneousSubmodule_fg σ K r).map _)
  have total : V = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (apolarIdeal top)) x
    change quotientMap top p ∈ V
    rw [← MvPolynomial.sum_homogeneousComponent (φ:=p), map_sum]
    apply Submodule.sum_mem
    intro r _
    by_cases inside : r ≤ d
    · have contain : grade top r ≤ V := by
        change grade top r ≤ ⨆ a ∈ Finset.range (d+1), grade top a
        have inRange : r ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
        exact (le_iSup (fun _ : r ∈ Finset.range (d+1) => grade top r) inRange).trans
          (le_iSup (fun a : ℕ => ⨆ _h : a ∈ Finset.range (d+1), grade top a) r)
      exact contain ⟨_,MvPolynomial.homogeneousComponent_mem _ _,rfl⟩
    · have pMem := homogeneous_above_mem_apolar top (MvPolynomial.homogeneousComponent_mem r p)
        (by omega : d<r)
      rw [(quotientMap_zero_iff top _).mpr pMem]
      exact Submodule.zero_mem _
  exact Module.finite_def.mpr (total ▸ fg)

theorem algebra_artinian [Finite σ] (top : H σ K d →ₗ[K] K) : IsArtinianRing (AlgebraOf top) := by
  have finite := algebra_finite top
  exact IsArtinianRing.of_finite K (AlgebraOf top)

/-- Supply exactly the standard graded Gorenstein pairing data used by
the necessity side, now from the constructed quotient. -/
def gradedSource (top : H σ K d →ₗ[K] K) (nonzero : top ≠ 0) :
    GradedSource K (AlgebraOf top) d where
  piece := grade top
  piece_mul := grade_mul top
  generated := grade_generated top
  top_dimension := grade_top_dimension top nonzero
  trace := trace top
  perfect r _ := pairing_perfect top r


/-- The polynomial's homogeneous projections descend to the quotient
because the actual apolar ideal is homogeneous. -/
def quotientProjector (top : H σ K d →ₗ[K] K) (l : ℕ) : AlgebraOf top →ₗ[K] AlgebraOf top :=
  ((apolarIdeal top).restrictScalars K).liftQ
    ((quotientMap top).toLinearMap.comp (MvPolynomial.homogeneousComponent l))
    (by
      intro p hp
      apply LinearMap.mem_ker.mpr
      change quotientMap top (MvPolynomial.homogeneousComponent l p) = 0
      exact (quotientMap_zero_iff top _).mpr
        (MvPolynomial.homogeneousComponent_mem_of_mem (apolarIdeal_homogeneous top) hp l))

theorem quotientProjector_on_grade (top : H σ K d →ₗ[K] K) (l r : ℕ) {x : AlgebraOf top}
    (inGrade : x ∈ grade top r) :
    quotientProjector top l x = if l=r then x else 0 := by
  obtain ⟨p,hp,rfl⟩ := inGrade
  change quotientMap top (MvPolynomial.homogeneousComponent l p) = _
  rw [MvPolynomial.homogeneousComponent_of_mem hp]
  by_cases eq : l=r
  · rw [ite_eq_left eq, ite_eq_left eq]
    rfl
  · rw [ite_eq_right eq, ite_eq_right eq, map_zero]

theorem grade_independent (top : H σ K d →ₗ[K] K) : iSupIndep (grade top) := by
  rw [iSupIndep_def]
  intro l
  have killed : (⨆ r, ⨆ _h : r ≠ l, grade top r) ≤ (quotientProjector top l).ker := by
    apply iSup_le
    intro r
    apply iSup_le
    intro ne x hx
    exact LinearMap.mem_ker.mpr
      ((quotientProjector_on_grade top l r hx).trans (ite_eq_right ne.symm))
  apply disjoint_iff_inf_le.mpr
  intro x hx
  have fixed := (quotientProjector_on_grade top l l hx.1).trans (ite_eq_left rfl)
  have zero := LinearMap.mem_ker.mp (killed hx.2)
  exact (Submodule.mem_bot K).mpr (fixed.symm.trans zero)

theorem grade_iSup_eq_top (top : H σ K d →ₗ[K] K) : (⨆ l, grade top l) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (apolarIdeal top) x
  change quotientMap top p ∈ _
  rw [← MvPolynomial.sum_homogeneousComponent (φ:=p), map_sum]
  apply Submodule.sum_mem
  intro l _
  apply le_iSup (grade top) l
  exact ⟨_,MvPolynomial.homogeneousComponent_mem _ _,rfl⟩

/-- The quotient carries the genuine standard grading. -/
@[instance_reducible]
def standardGrading (top : H σ K d →ₗ[K] K) : GradedAlgebra (grade top) := by
  letI : SetLike.GradedMonoid (grade top) :=
    { one_mem := ⟨1,SetLike.GradedOne.one_mem,map_one (quotientMap top)⟩
      mul_mem := by
        intro i j a b ha hb
        exact grade_mul top i j (Submodule.mul_mem_mul ha hb) }
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (grade_independent top) (grade_iSup_eq_top top)).gradedAlgebra


/-- Complementary Hilbert entries of the actual apolar quotient agree,
by either direction of its perfect trace pairing. -/
theorem grade_symmetry [Finite σ] (top : H σ K d →ₗ[K] K) {r : ℕ} (within : r ≤ d) :
    finrank K (grade top (d-r)) = finrank K (grade top r) := by
  have finite : Module.Finite K (AlgebraOf top) := algebra_finite top
  have le (a : ℕ) : finrank K (grade top a) ≤ finrank K (grade top (d-a)) := by
    let f := (PencilCost.traceDual (grade top (d-a)) (trace top)).domRestrict (grade top a)
    have inj : Function.Injective f := by
      intro u v same
      exact Subtype.ext (pairing_perfect top a u.property v.property same)
    have bound := LinearMap.finrank_le_finrank_of_injective inj
    change finrank K (grade top a) ≤ finrank K (Module.Dual K (grade top (d-a))) at bound
    rwa [Subspace.dual_finrank_eq] at bound
  refine le_antisymm ?_ (le r)
  have other := le (d-r)
  rwa [show d-(d-r)=r by omega] at other

/-- A positive homogeneous dimension certifies a nonzero top trace. -/
theorem top_ne_zero_of_positive_grade (top : H σ K d →ₗ[K] K) (r : ℕ)
    (positive : 0 < finrank K (grade top r)) : top ≠ 0 := by
  intro zero
  have paired : degreePairing (0 : H σ K d →ₗ[K] K) r = 0 := by
    ext p q
    rfl
  rw [grade_finrank, apolar_quotientPiece_finrank, zero, paired, LinearMap.range_zero,
    finrank_bot] at positive
  exact (lt_irrefl 0) positive

end

end KiwiLean.R401.ApolarAlgebra
