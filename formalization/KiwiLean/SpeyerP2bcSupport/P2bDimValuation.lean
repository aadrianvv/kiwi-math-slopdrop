module

public import KiwiLean.SpeyerP2bcSupport.P2bGValuation
public import KiwiLean.SpeyerP2bcSupport.P2bComponentDimension

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

theorem actualG_signed_dimension_valuation {n : ℕ} {I : Type*} [Fintype I]
    (M : Matroid (Fin (n+2))) (hM : M.E=univ) (N : I→Matroid (Fin (n+2)))
    (hN : ∀ i,(N i).E=univ)
    (hc : cleanGround M) (hcn : ∀ i,cleanGround (N i))
    (h : ∀ x, indicator (matroidBasePolytope M) x=
      ∑ i,(-1:ℚ)^(Module.finrank ℝ (basePolyDirection M)+Module.finrank ℝ (basePolyDirection (N i))) *
        indicator (matroidBasePolytope (N i)) x) :
    actualG M=∑ i,actualG (N i) := by
  apply actualG_signed_indicator_valuation M hM N hN hc hcn
  intro x
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have p := basePolyDirection_finrank M hM
  have q := basePolyDirection_finrank (N i) (hN i)
  have he : Module.finrank ℝ (basePolyDirection M)+Module.finrank ℝ (basePolyDirection (N i))+
      (circuitComponentCount M+circuitComponentCount (N i))=
      Fintype.card (Fin (n+2))+Fintype.card (Fin (n+2)) := by omega
  have T (k : ℕ) : (-1:ℚ)^(k+k)=1 := by rw [←two_mul,pow_mul]; norm_num
  have e := congrArg (fun a : ℕ => (-1:ℚ)^a) he
  rw [pow_add,T] at e
  have H := congrArg (fun z : ℚ=>z*(-1:ℚ)^(circuitComponentCount M+circuitComponentCount (N i))) e
  rw [mul_assoc,←pow_add,T,mul_one,one_mul] at H
  rw [H]

#print axioms actualG_signed_dimension_valuation
end KiwiLean.Speyer.Structure.Penultimate
