module

public import KiwiLean.SpeyerP2bcSupport.P2bActualValuation
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualG

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

variable {n : ℕ}

private theorem fullGround_actualH_eq (M : Matroid (Fin (n+2))) (hg : M.E=univ) (hc : cleanGround M)
    (T : Fin (n+2)→ℝˣ) (hT : Function.Injective T) :
    actualH M=classicalHPoly M (fun e=>(T e:ℝ)) := by
  have H := actualH_eq_chart M (id : Fin (n+2)→Fin (n+2)) Function.injective_id
    (by simpa using hg.symm) hc T hT
  simpa using H

theorem actualG_signed_indicator_valuation {I : Type*} [Fintype I]
    (M : Matroid (Fin (n+2))) (hM : M.E=univ) (N : I→Matroid (Fin (n+2)))
    (hN : ∀ i,(N i).E=univ)
    (hc : cleanGround M) (hcn : ∀ i,cleanGround (N i))
    (h : ∀ x, indicator (matroidBasePolytope M) x=
      ∑ i,(-1:ℚ)^(circuitComponentCount M+circuitComponentCount (N i)) *
        indicator (matroidBasePolytope (N i)) x) :
    actualG M=∑ i,actualG (N i) := by
  classical
  let T := standardCharacters (n+2)
  have ht := standardCharacters_injective (n+2)
  have hH := classicalH_indicator_valuation T ht M hM N hN _
    (fun e=>(hc e (hM ▸ mem_univ e)).2)
    (fun i e=>(hcn i e (hN i ▸ mem_univ e)).2) h
  simp_rw [←fullGround_actualH_eq M hM hc T ht,
    ←fun i=>fullGround_actualH_eq (N i) (hN i) (hcn i) T ht] at hH
  have norm (Q : Matroid (Fin (n+2))) (hQ : Q.E=univ) (hQclean : cleanGround Q) :
      actualG Q=gFromH (circuitComponentCount Q) (actualH Q) := by
    have ne : Q.E≠∅ := by rw [hQ]; exact Set.univ_nonempty.ne_empty
    rw [actualG,ite_eq_right ne,ite_eq_left hQclean]
  ext j
  simp only [finsetSum_coeff,norm M hM hc,fun i=>norm (N i) (hN i) (hcn i),gFromH_coeff]
  have Cj := congrArg (fun u : ℝ[X]=>u.coeff j) hH
  simp only [finsetSum_coeff,coeff_C_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one] at Cj
  rw [Cj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,←pow_add]
  have H (k : ℕ) : (-1:ℝ)^(k+k)=1 := by rw [←two_mul, pow_mul]; norm_num
  have eq : circuitComponentCount M+j+(circuitComponentCount M+circuitComponentCount (N i))=
      (circuitComponentCount M+circuitComponentCount M)+(circuitComponentCount (N i)+j) := by omega
  rw [eq,pow_add,H,one_mul]

#print axioms actualG_signed_indicator_valuation
end KiwiLean.Speyer.Structure.Penultimate
