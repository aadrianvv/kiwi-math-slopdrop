module

public import KiwiLean.R402.IrrelevantHeight
public import Mathlib.Algebra.Module.Injective

/-!
# A finite homogeneous reduction is unchanged by localization

Every denominator with nonzero scalar constant term is already
a unit in the finite homogeneous quotient: otherwise it would lie
in a proper ideal over the quotient ideal, which is contained in
the irrelevant ideal. Clear the denominator of an arbitrary
localized quotient element and multiply by its inverse already
lying in the global quotient. This strengthens the faithful
embedding to the literal quotient ring equivalence.
-/

@[expose] public section

open Function Module

namespace KiwiLean.R402.FiniteHomogeneousReductionLocalization

open HomogeneousLocalizationFaithful IrrelevantLocalDepth IrrelevantHeight

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- A denominator outside the irrelevant ideal is already a unit
in a finite homogeneous quotient. -/
theorem unit_in_finite_homogeneous_quotient_of_outside (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (finite : Module.Finite K (A ⧸ I))
    {s : A} (outside : s ∉ irrelevantIdeal G) : IsUnit (Ideal.Quotient.mk I s) := by
  by_contra missing
  let M := Ideal.span ({Ideal.Quotient.mk I s} : Set (A ⧸ I))
  have proper : M ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr missing
  let p := M.comap (Ideal.Quotient.mk I)
  have pProper : p ≠ ⊤ := Ideal.comap_ne_top _ proper
  have above : I ≤ p := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact M.zero_mem
  have member : s ∈ p := Ideal.subset_span (Set.mem_singleton _)
  exact outside (prime_le_irrelevant_of_finite_homogeneous_quotient G connected homogeneous
    finite pProper above member)

/-- The genuine canonical map on quotients is an isomorphism; no
prior choice of a parameter basis or injective module is used. -/
def finiteHomogeneousQuotientEquivLocalized (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (finite : Module.Finite K (A ⧸ I))
    (D : Submonoid A) (outside : ∀ d ∈ D, d ∉ irrelevantIdeal G)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization D B] :
    A ⧸ I ≃+* B ⧸ I.map (algebraMap A B) := by
  let J := I.map (algebraMap A B)
  let q : A ⧸ I →+* B ⧸ J := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
  refine RingEquiv.ofBijective q
    ⟨quotientMap_injective_of_homogeneous G connected homogeneous D outside B, ?_⟩
  intro y
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨a,s⟩, clear⟩ := IsLocalization.surj D b
  let u := Ideal.Quotient.mk I (s : A)
  have unit : IsUnit u :=
    unit_in_finite_homogeneous_quotient_of_outside G connected homogeneous finite (outside s s.property)
  obtain ⟨c, inverse⟩ := unit.exists_right_inv
  refine ⟨c * Ideal.Quotient.mk I a, ?_⟩
  apply (unit.map q).mul_left_cancel
  calc
    q u * q (c * Ideal.Quotient.mk I a) = q ((u*c) * Ideal.Quotient.mk I a) := by
      simp only [map_mul,mul_assoc]
    _ = q (Ideal.Quotient.mk I a) := by rw [inverse,one_mul]
    _ = Ideal.Quotient.mk J (algebraMap A B a) := rfl
    _ = q u * Ideal.Quotient.mk J b := by
      change Ideal.Quotient.mk J (algebraMap A B a) =
        Ideal.Quotient.mk J (algebraMap A B (s : A)) * Ideal.Quotient.mk J b
      rw [← map_mul, mul_comm (algebraMap A B (s : A)) b, clear]

@[simp]
theorem finiteHomogeneousQuotientEquivLocalized_mk (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (finite : Module.Finite K (A ⧸ I))
    (D : Submonoid A) (outside : ∀ d ∈ D, d ∉ irrelevantIdeal G)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization D B] (a : A) :
    finiteHomogeneousQuotientEquivLocalized G connected homogeneous finite D outside B
      (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (I.map (algebraMap A B)) (algebraMap A B a) := rfl

variable [(irrelevantIdeal G).IsPrime]

/-- The exact same list as in a local regular-sequence theorem appears
in the target, via mapping each original linear parameter. -/
def linearParameterQuotientEquivLocal (connected : G 0 = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1) (finite : Module.Finite K (A ⧸ Ideal.ofList xs)) :
    let B := LocalRingAtIrrelevant G
    A ⧸ Ideal.ofList xs ≃+* B ⧸ Ideal.ofList (xs.map (algebraMap A B)) := by
  let p := irrelevantIdeal G
  let B := LocalRingAtIrrelevant G
  change A ⧸ Ideal.ofList xs ≃+* B ⧸ Ideal.ofList (xs.map (algebraMap A B))
  rw [← Ideal.map_ofList]
  exact finiteHomogeneousQuotientEquivLocalized G connected
    (Ideal.homogeneous_span G _ fun x hx => ⟨1,linear x hx⟩) finite
    p.primeCompl (fun _ hx => Ideal.mem_primeCompl_iff.mp hx) B

/-- A local self-injectivity certificate descends to the actual
unlocalized finite-dimensional Artinian quotient. -/
theorem selfInjective_parameterQuotient_of_local (connected : G 0 = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1) (finite : Module.Finite K (A ⧸ Ideal.ofList xs))
    (localSelf : let B := LocalRingAtIrrelevant G
      let Q := B ⧸ Ideal.ofList (xs.map (algebraMap A B))
      Module.Injective Q Q) :
    Module.Injective (A ⧸ Ideal.ofList xs) (A ⧸ Ideal.ofList xs) := by
  let e := linearParameterQuotientEquivLocal G connected xs linear finite
  let _ := localSelf
  exact Module.Injective.of_ringEquiv e.symm e.symm.toSemilinearEquiv

end

end KiwiLean.R402.FiniteHomogeneousReductionLocalization
