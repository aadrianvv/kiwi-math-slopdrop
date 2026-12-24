module

public import KiwiLean.R402.ApolarDoubleCutKernel

@[expose] public section

/-!
# The Hilbert budget of a square-zero span

R402 §1, equation (1). A homogeneous span E in an actual apolar algebra
gives a homogeneous annihilator in the original polynomial ring. In
complementary degree the quotient is E*, by restriction of the perfect
trace. In E's own degree, the quotient does not see E, since E²=0.
Rank-nullity adds exactly those two charges.
-/

namespace KiwiLean.R402.SquareZeroHilbertBudget

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.PencilCost
open R402.ApolarDoubleCutKernel R402.HyperplaneSequence

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] {d : ℕ}

/-- The polynomial preimage of the ideal annihilating every element of E. -/
def spanAnnihilator (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top)) :
    Ideal (MvPolynomial σ K) :=
  ((⊥ : Ideal (AlgebraOf top)).colon (E : Set (AlgebraOf top))).comap
    (quotientMap top).toRingHom

theorem mem_spanAnnihilator (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top))
    (p : MvPolynomial σ K) :
    p ∈ spanAnnihilator top E ↔ ∀ u ∈ E, quotientMap top p * u = 0 := by
  simp only [spanAnnihilator,Ideal.mem_comap,Submodule.mem_colon,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,smul_eq_mul,Ideal.mem_bot]
  rfl

theorem apolar_le_spanAnnihilator (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top)) :
    apolarIdeal top ≤ spanAnnihilator top E := by
  intro p inApolar
  apply (mem_spanAnnihilator top E p).mpr
  intro u _
  rw [(quotientMap_zero_iff top p).mpr inApolar, zero_mul]

/-- Each homogeneous component still annihilates E: multiply by a
homogeneous representative of u∈E, then take the matching degree. -/
theorem spanAnnihilator_homogeneous (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top))
    {s : ℕ} (graded : E ≤ grade top s) :
    (spanAnnihilator top E).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K) := by
  intro r p killed
  rw [decompose_eq_component]
  apply (mem_spanAnnihilator top E _).mpr
  intro u hu
  obtain ⟨v,hv,eq⟩ := graded hu
  change quotientMap top v = u at eq
  rw [← eq,← map_mul,mul_comm]
  apply (quotientMap_zero_iff top _).mpr
  have prodKilled := (mem_spanAnnihilator top E p).mp killed u hu
  rw [← eq,← map_mul,mul_comm] at prodKilled
  have prodInIdeal := (quotientMap_zero_iff top _).mp prodKilled
  have hPart := MvPolynomial.homogeneousComponent_mem_of_mem
    (apolarIdeal_homogeneous top) prodInIdeal (s+r)
  have partEq : MvPolynomial.homogeneousComponent (s+r) (v*p) =
      v * MvPolynomial.homogeneousComponent r p := by
    simpa only [decompose_eq_component,show s≤s+r by omega,ite_true,show s+r-s=r by omega] using
      (DirectSum.coe_decompose_mul_of_left_mem (MvPolynomial.homogeneousSubmodule σ K)
        (b := p) (s+r) hv)
  rwa [partEq] at hPart

/-- On the top homogeneous degree it is enough to test the scalar trace. -/
theorem top_trace_zero_iff (top : H σ K d →ₗ[K] K) {a : AlgebraOf top}
    (graded : a ∈ grade top d) : trace top a = 0 ↔ a = 0 := by
  obtain ⟨p,hp,rfl⟩ := graded
  have eq : top (⟨p,hp⟩ : H σ K d) = 0 ↔ p ∈ apolarIdeal top := by
    rw [← LinearMap.mem_ker,top_ker]
    rfl
  change trace top (quotientMap top p) = 0 ↔ quotientMap top p = 0
  rw [trace_quotientMap,quotientMap_zero_iff,
    show extendTop top p = top (⟨p,hp⟩ : H σ K d) from extendTop_at_top top ⟨p,hp⟩]
  exact eq

/-- The trace map from degree d-s to the dual of E, with domain taken
in the polynomial presentation to identify its actual ideal kernel. -/
def pairedRepresentative (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top))
    (s : ℕ) : H σ K (d-s) →ₗ[K] Module.Dual K E :=
  ((traceDual E (trace top)).domRestrict (grade top (d-s))).comp
    (gradeOfRepresentative top (d-s))

theorem pairedRepresentative_surjective [Finite σ] (top : H σ K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) {s : ℕ} (inside : s ≤ d) (graded : E ≤ grade top s) :
    Function.Surjective (pairedRepresentative top E s) := by
  let restriction := (Submodule.inclusion graded).dualMap
  have ontoRestriction : Function.Surjective restriction :=
    LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective graded)
  have balance : d-(d-s)=s := by omega
  have ontoPairing := tracePairing_surjective top (s:=d-s) (Nat.sub_le _ _)
  rw [balance] at ontoPairing
  intro φ
  obtain ⟨ψ,hψ⟩ := ontoRestriction φ
  obtain ⟨u,hu⟩ := ontoPairing ψ
  obtain ⟨p,hp⟩ := gradeOfRepresentative_surjective top (d-s) u
  refine ⟨p,?_⟩
  change (traceDual E (trace top)) (gradeOfRepresentative top (d-s) p : AlgebraOf top) = φ
  rw [hp,← hψ,← hu]
  rfl

theorem pairedRepresentative_kernel (top : H σ K d →ₗ[K] K) (E : Submodule K (AlgebraOf top))
    {s : ℕ} (inside : s ≤ d) (graded : E ≤ grade top s) :
    (pairedRepresentative top E s).ker = idealDegree (spanAnnihilator top E) (d-s) := by
  ext p
  rw [LinearMap.mem_ker]
  change pairedRepresentative top E s p = 0 ↔ (p : MvPolynomial σ K) ∈ spanAnnihilator top E
  rw [mem_spanAnnihilator]
  have atTop (u : E) : quotientMap top p * (u : AlgebraOf top) ∈ grade top d := by
    have product := grade_mul top (d-s) s (Submodule.mul_mem_mul
      (show quotientMap top p ∈ grade top (d-s) from ⟨p,p.property,rfl⟩) (graded u.property))
    rwa [show d-s+s=d by omega] at product
  constructor
  · intro vanishes u hu
    exact (top_trace_zero_iff top (atTop ⟨u,hu⟩)).mp
      (DFunLike.congr_fun vanishes (⟨u,hu⟩ : E))
  · intro killed
    apply LinearMap.ext
    intro u
    change trace top (quotientMap top p * (u : AlgebraOf top)) = 0
    rw [killed u u.property,map_zero]

/-- The complementary quotient degree has exactly the dimension of E. -/
theorem complementary_hilbert_eq [Finite σ] (top : H σ K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) {s : ℕ} (inside : s ≤ d) (graded : E ≤ grade top s) :
    finrank K (quotientPiece (spanAnnihilator top E) (d-s)) = finrank K E := by
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  have dimensions := ((pairedRepresentative top E s).quotKerEquivOfSurjective
    (pairedRepresentative_surjective top E inside graded)).finrank_eq
  rw [pairedRepresentative_kernel top E inside graded,Subspace.dual_finrank_eq] at dimensions
  exact dimensions

/-- The paper's exact equation (1), with the actual Hilbert quotient
and both finite-dimensional bounds. -/
theorem squareZero_hilbert_budget [Finite σ] (top : H σ K d →ₗ[K] K)
    (E : Submodule K (AlgebraOf top)) {s : ℕ} (graded : E ≤ grade top s) (squareZero : E*E=⊥) :
    finrank K E + finrank K (quotientPiece (spanAnnihilator top E) s) ≤
      finrank K (grade top s) ∧ finrank K (grade top s) ≤ finrank K (H σ K s) := by
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  let _ : FiniteDimensional K (H σ K s) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K s)
  let J := spanAnnihilator top E
  let F := gradeToQuotient top J (apolar_le_spanAnnihilator top E) s
  have onto : Function.Surjective F := gradeToQuotient_surjective top J _ s
  have E_in_kernel : E.comap (grade top s).subtype ≤ F.ker := by
    intro u hu
    have uE : u.val ∈ E := hu
    obtain ⟨p,hp⟩ := gradeOfRepresentative_surjective top s u
    apply LinearMap.mem_ker.mpr
    rw [← hp]
    change gradeToQuotient top J (apolar_le_spanAnnihilator top E) s
      (gradeOfRepresentative top s p) = 0
    rw [gradeToQuotient_on_representative,Submodule.Quotient.mk_eq_zero]
    change (p : MvPolynomial σ K) ∈ J
    apply (mem_spanAnnihilator top E p).mpr
    intro v vE
    have uEq : quotientMap top p = u.val := congrArg Subtype.val hp
    rw [uEq]
    have prod : u.val*v ∈ E*E := Submodule.mul_mem_mul uE vE
    rwa [squareZero,Submodule.mem_bot] at prod
  have rankE := Submodule.finrank_mono E_in_kernel
  rw [← Submodule.finrank_map_subtype_eq (grade top s),
    Submodule.map_comap_subtype,inf_eq_right.mpr graded] at rankE
  have rankSum := LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rankSum
  constructor
  · change finrank K E + finrank K (quotientPiece J s) ≤ finrank K (grade top s)
    omega
  · exact LinearMap.finrank_le_finrank_of_surjective (gradeOfRepresentative_surjective top s)

end

end KiwiLean.R402.SquareZeroHilbertBudget
