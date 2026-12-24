module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotActualH

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped BigOperators Classical Polynomial

variable {I : Type*} [Fintype I]

noncomputable def plusProd (A : Finset I) (a : I → ℝ) : ℝ[X] :=
  ∏ i∈A, (1+C (a i)*X)

omit [Fintype I] in
theorem plusProd_top (A : Finset I) (a : I → ℝ) :
    (plusProd A a).coeff A.card=∏ i∈A, a i := by
  rw [plusProd,prod_one_CX_coeff]
  simp

theorem prod_filter_piecewise {R : Type*} [CommMonoid R] (A : Set I) (f g : I → R) :
    (∏ i, if i∈A then f i else g i) =
      (∏ i∈Finset.univ.filter (fun i=>i∈A), f i) *
      (∏ i∈Finset.univ.filter (fun i=>i∉A), g i) := by
  rw [←Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i=>i∈A) (fun i=>if i∈A then f i else g i)]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i hi
  · rw [ite_eq_left (Finset.mem_filter.mp hi).2]
  · rw [ite_eq_right (Finset.mem_filter.mp hi).2]

theorem coeff_separated {P Q : ℝ[X]} (a : ℝ) (i j : ℕ) :
    (((C (C a * P) : BiPoly) * Q.map C).coeff j).coeff i =
      a * P.coeff i * Q.coeff j := by
  rw [coeff_C_mul,coeff_map, mul_comm (C a*P),←mul_assoc,←C_mul,coeff_C_mul]
  ring

noncomputable def basisAxisBi {n : ℕ} (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) : BiPoly :=
  ∑ B∈Finset.univ.filter (fun B => M.IsBase B),
    let P := plusProd (Finset.univ.filter (fun i => i∈B)) (fun i => (T i : ℝ)⁻¹)
    let Q := plusProd (Finset.univ.filter (fun i => i∉B)) (fun i => (T i : ℝ))
    C (C (basisHilbert (torusScalar T) (torusScalar_root_ne T ht) M hg B) * P) * Q.map C

theorem axisBi_eq_basisAxisBi {n : ℕ} (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) :
    axisBi T M=basisAxisBi T ht M hg := by
  apply evalBi_ext
  intro u v
  rw [axisBi_eval (by omega) T ht M hg,axisSum_eq_classical]
  simp only [classicalF0,basisAxisBi,map_sum]
  apply Finset.sum_congr rfl
  intro B _
  have E₁ (p : ℝ[X]) : evalBi u v (C p)=p.eval u := by simp [evalBi]
  have E₂ (p : ℝ[X]) : evalBi u v (p.map C)=p.eval v := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg' => simp [hf,hg']
    | monomial j c => simp [Polynomial.map_monomial,evalBi,eval₂_monomial]
  rw [map_mul,E₁,E₂,eval_mul,eval_C,exteriorWeight,prod_filter_piecewise]
  simp only [plusProd,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,div_eq_mul_inv]
  ring_nf

theorem axisBi_top_basis_formula {n : ℕ} (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) (j : ℕ) :
    (((axisBi T M).coeff j).coeff M.eRank.toNat) =
    ∑ B∈Finset.univ.filter (fun B => M.IsBase B),
      basisHilbert (torusScalar T) (torusScalar_root_ne T ht) M hg B *
      (∏ i∈Finset.univ.filter (fun i=>i∈B), (T i : ℝ)⁻¹) *
      (plusProd (Finset.univ.filter (fun i=>i∉B)) (fun i=>(T i : ℝ))).coeff j := by
  rw [axisBi_eq_basisAxisBi T ht M hg,basisAxisBi,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro B hB
  have H := congrArg ENat.toNat (Finset.mem_filter.mp hB).2.encard_eq_eRank
  have b : ((Finset.univ : Finset (Fin (n+2))).filter (fun i=>i∈B)).card=M.eRank.toNat := by
    have Hc : ↑((Finset.univ : Finset (Fin (n+2))).filter (fun i=>i∈B))=B := by ext i; simp
    rw [←Hc,encard_coe_eq_coe_finsetCard,ENat.toNat_natCast] at H
    exact H
  rw [coeff_separated,←b,plusProd_top]

#print axioms axisBi_top_basis_formula
end KiwiLean.Speyer.Structure.Cells
