module

public import KiwiLean.SpeyerP2bcSupport.P2bBasisValuation
public import KiwiLean.SpeyerP2aFullSupport.SpeyerHPolynomial

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators MonoidAlgebra

variable {n : ℕ}

private theorem basePolytope_closed (M : Matroid (Fin (n+1))) :
    IsClosed (matroidBasePolytope M) := by
  exact ((Set.toFinite {B | M.IsBase B}).image (baseVector (E:=Fin (n+1)))).isCompact_convexHull (𝕜 := ℝ) |>.isClosed

theorem basisHilbert_indicator_valuation {I : Type*} [Fintype I] {K : Type*} [Field K]
    (φ : ℚ[RootLattice n]→+*K) (hφ : ∀ i j : Fin (n+1),
      i≠j → φ (rootDifference (latticeRoot i j))≠0)
    (M : Matroid (Fin (n+1))) (hM : M.E=univ) (N : I→Matroid (Fin (n+1)))
    (hN : ∀ i,(N i).E=univ) (a : I→ℚ)
    (h : ∀ x, indicator (matroidBasePolytope M) x=∑ i,a i*indicator (matroidBasePolytope (N i)) x)
    (B : Set (Fin (n+1))) :
    basisHilbert φ hφ M hM B = ∑ i,(a i:K)*basisHilbert φ hφ (N i) (hN i) B := by
  classical
  let inst : SMul ℚ[RootLattice n] (RootLattice n → ℚ) :=
    (inferInstance : Module ℚ[RootLattice n] (RootLattice n → ℚ)).toDistribMulAction.toDistribSMul.toSMul
  obtain ⟨W,hW⟩ := basisHilbert_ambient_exists φ hφ M hM B
  choose F hF using fun i=>basisHilbert_ambient_exists φ hφ (N i) (hN i) B
  have E : tangentLattice (ambientLattice n) (matroidBasePolytope M) (baseVector B)
      = ∑ i, MonoidAlgebra.single (1 : RootLattice n) (a i) •
          tangentLattice (ambientLattice n) (matroidBasePolytope (N i)) (baseVector B) := by
    funext g
    simp only [Finset.sum_apply,single_smul_apply,inv_one,one_mul,tangentLattice]
    apply tangent_indicator_finite_relation _ _ _ (convex_convexHull ℝ _)
      (basePolytope_closed M) (fun i=>convex_convexHull ℝ _) (fun i=>basePolytope_closed (N i)) h
  have L := evalWitness_finite_relation _ _ F W etaLattice_injective E
  have K (r : ℚ) : φ (MonoidAlgebra.single (1 : RootLattice n) r)=(r:K) := by
    change (φ.comp MonoidAlgebra.singleOneRingHom) r = _
    exact map_ratCast _ _
  simpa only [hW,hF,K] using L

theorem classicalF0_indicator_valuation {I : Type*} [Fintype I] {K : Type*} [Field K] [Algebra ℚ K]
    (T : Fin (n+2)→Kˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E=univ) (N : I→Matroid (Fin (n+2)))
    (hN : ∀ i,(N i).E=univ) (a : I→ℚ)
    (h : ∀ x, indicator (matroidBasePolytope M) x=∑ i,a i*indicator (matroidBasePolytope (N i)) x)
    (u v : K) :
    classicalF0 T hT M hM u v=∑ i,(a i:K)*classicalF0 T hT (N i) (hN i) u v := by
  classical
  have allB (Q : Matroid (Fin (n+2))) (hQ : Q.E=univ) :
      classicalF0 T hT Q hQ u v =
        ∑ B, basisHilbert (torusScalar T) (torusScalar_root_ne T hT) Q hQ B * exteriorWeight T u v B := by
    unfold classicalF0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _=>?_
    by_cases hB : Q.IsBase B
    · simp [hB]
    · simp [hB,basisHilbert]
  simp_rw [allB]
  simp only [basisHilbert_indicator_valuation (torusScalar T) (torusScalar_root_ne T hT) M hM N hN a h,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem classicalH_indicator_valuation {I : Type*} [Fintype I]
    (T : Fin (n+2)→ℝˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E=univ) (N : I→Matroid (Fin (n+2)))
    (hN : ∀ i,(N i).E=univ) (a : I→ℚ)
    (hC : ∀ e, ¬M.IsColoop e) (hCN : ∀ i e, ¬(N i).IsColoop e)
    (h : ∀ x, indicator (matroidBasePolytope M) x=∑ i,a i*indicator (matroidBasePolytope (N i)) x) :
    classicalHPoly M (fun e=>(T e:ℝ)) =
      ∑ i, Polynomial.C (a i:ℝ)*classicalHPoly (N i) (fun e=>(T e:ℝ)) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    classicalHPoly_evaluate _ hM hC T hT,fun i=>classicalHPoly_evaluate _ (hN i) (hCN i) T hT]
  exact classicalF0_indicator_valuation T hT M hM N hN a h (x-1) (-1)

#print axioms basisHilbert_indicator_valuation
#print axioms classicalH_indicator_valuation
end KiwiLean.Speyer.Structure.Penultimate
