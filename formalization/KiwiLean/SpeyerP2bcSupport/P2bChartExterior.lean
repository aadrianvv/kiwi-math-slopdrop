module

public import KiwiLean.SpeyerP2bcSupport.P2bChartCoefficient
public import KiwiLean.SpeyerP2bcSupport.P2bExteriorTop
public import KiwiLean.SpeyerP2aFullSupport.SpeyerFinkSpeyerReplay

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

def minusTorus {n : ℕ} (T : Fin n→ℝˣ) : Fin n→ℝˣ :=
  fun i=> -T i

theorem minusTorus_injective {n : ℕ} {T : Fin n→ℝˣ} (ht : Function.Injective T) :
    Function.Injective (minusTorus T) := fun _ _ h=>ht (neg_injective h)

theorem evalQuotientBi_base_C (x y : ℝ) (P : ℝ[X]) :
    evalQuotientBi x y (C P)=P.eval x := by simp [evalQuotientBi]

theorem evalQuotientBi_base_map (x y : ℝ) (P : ℝ[X]) :
    evalQuotientBi x y (P.map C)=P.eval y := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial j c => simp [Polynomial.map_monomial,evalQuotientBi]

theorem chartPoly_eq_diagonalExterior {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (w₁ w₂ l u : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (w₂-w₁))
    (hcap : CapturesShiftedFaces w₁ w₂ l u) (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T) :
    diagonalExteriorSum T ht M hg = chartPoly M w₁ w₂ l u (minusTorus T) := by
  apply evalQuotientBi_ext
  intro x y
  rw [eval_chartPoly,← exact_raw_quotient_localization M hg w₁ w₂ l u hgen hcap
    (minusTorus T) (minusTorus_injective ht)]
  let f (B : Set (Fin (n+2))) : ℝ :=
    (plusProd (Finset.univ.filter fun i=>i∉B) (fun i=>-(T i : ℝ))).eval x *
    (plusProd (Finset.univ.filter fun i=>i∉B) (fun i=>-(T i : ℝ))).eval y
  simp only [diagonalExteriorSum,map_sum,map_mul,evalQuotientBi_base_C,evalQuotientBi_base_map,eval_C,mul_assoc]
  change (∑ B∈Finset.univ.filter (fun B=>M.IsBase B),
    basisHilbert (torusScalar T) (torusScalar_root_ne T ht) M hg B*f B) = _
  rw [weighted_basisHilbert_sum (torusScalar T) (torusScalar_root_ne T ht) M hg f]
  unfold orderedQuotientLocalization
  apply Finset.sum_congr rfl
  intro s _
  have K (a : ℝ) : localQuotientProduct (orderBasisFlag M s) (fun i => (minusTorus T (s i) : ℝ)) a =
      (plusProd (Finset.univ.filter fun i=>i∉greedyPrefixSet M s (n+2)) (fun i=>-(T i : ℝ))).eval a := by
    unfold plusProd localQuotientProduct
    rw [eval_prod,Finset.prod_filter]
    conv_rhs => rw [← Equiv.prod_comp s]
    apply Finset.prod_congr rfl
    intro i _
    cases h : orderBasisFlag M s i <;>
      simp [greedyFlag_mem, h, minusTorus, mul_neg]
    exact mul_comm _ _
  rw [K x,K y, orderedHilbert_torus, ratioPathDenom_ofFn]
  simp only [minusTorus,Units.val_neg,neg_div_neg_eq]
  simp only [div_eq_mul_inv,f]
  ring

#print axioms chartPoly_eq_diagonalExterior
end KiwiLean.Speyer.Structure.Cells
