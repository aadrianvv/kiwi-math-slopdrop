module

public import KiwiLean.SpeyerP2bcSupport.P2bExteriorBasis

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def diagonalize : ℝ[X] →+* BiPoly :=
  eval₂RingHom ((C : ℝ[X] →+* BiPoly).comp (C : ℝ →+* ℝ[X])) (uu*vv)

theorem diagonalize_monomial (r : ℕ) (c : ℝ) :
    diagonalize (monomial r c) = monomial r (monomial r c) := by
  change (monomial r c).eval₂ _ (uu*vv)=_
  rw [eval₂_monomial]
  change C (C c) * (C (X : ℝ[X])*X)^r = _
  rw [mul_pow,←mul_assoc,←C_pow,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]

theorem diagonalize_coeff (F : ℝ[X]) (r : ℕ) :
    ((diagonalize F).coeff r).coeff r=F.coeff r := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial j c =>
    rw [diagonalize_monomial]
    by_cases H : j = r <;> simp only [coeff_monomial, H, ite_true, ite_false, coeff_zero]

theorem evalBi_diagonalize (F : ℝ[X]) (u v : ℝ) :
    evalBi u v (diagonalize F) = F.eval (u*v) := by
  change evalBi u v (F.eval₂ _ _) = _
  rw [hom_eval₂]
  have H : (evalBi u v).comp ((C : ℝ[X] →+* BiPoly).comp (C : ℝ →+* ℝ[X])) = RingHom.id ℝ := by
    ext x; exact evalBi_realBi u v x
  rw [H]
  simp only [map_mul,evalBi_uu,evalBi_vv]
  rfl

theorem pvToBi_coeff_diagonal (F : ℝ[X]) (r : ℕ) :
    ((pvToBi F).coeff r).coeff r=(F.comp (1-X)).coeff r := by
  have H : pvToBi F=diagonalize (F.comp (1-X)) := by
    apply evalBi_ext
    intro u v
    rw [eval_pvToBi,evalBi_diagonalize,eval_comp]
    simp
  rw [H,diagonalize_coeff]

theorem coeff_reflect_top (F : ℝ[X]) {r : ℕ} (h : F.natDegree ≤ r) :
    (F.comp (1-X)).coeff r=(-1:ℝ)^r*F.coeff r := by
  classical
  by_cases hx : F.natDegree=r
  · have hq : (1-X : ℝ[X]).natDegree=1 := by rw [show (1-X : ℝ[X]) = -(X-C 1) by simp, natDegree_neg,natDegree_X_sub_C]
    have H := coeff_comp_degree_mul_degree (p:=F) (q:=1-X) (by rw [hq]; decide)
    rw [hq,mul_one,hx] at H
    rw [H,show (1-X : ℝ[X]).leadingCoeff= -1 by rw [show (1-X : ℝ[X]) = -(X-C 1) by simp, leadingCoeff_neg,leadingCoeff_X_sub_C],←hx,coeff_natDegree,mul_comm]
  · have hq : (1-X : ℝ[X]).natDegree=1 := by rw [show (1-X : ℝ[X]) = -(X-C 1) by simp, natDegree_neg,natDegree_X_sub_C]
    have H := (natDegree_comp_le (p:=F) (q:=(1-X:ℝ[X])))
    rw [hq,mul_one] at H
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

noncomputable def rankTop {E : Type*} [Finite E] (M : Matroid E) : ℝ :=
  (actualG M).coeff M.eRank.toNat

theorem axisBi_above_rank {n : ℕ} (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) {i : ℕ} (hi : M.eRank.toNat < i) (j : ℕ) :
    ((axisBi T M).coeff j).coeff i = 0 := by
  rw [axisBi_eq_basisAxisBi T ht M hg,basisAxisBi,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro B hB
  have H := congrArg ENat.toNat (Finset.mem_filter.mp hB).2.encard_eq_eRank
  let L : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>i∈B)
  have he : ↑L=B := by ext x; simp [L]
  rw [←he,encard_coe_eq_coe_finsetCard,ENat.toNat_natCast] at H
  rw [coeff_separated]
  have z : (plusProd L (fun x=>(T x : ℝ)⁻¹)).coeff i=0 := by
    rw [plusProd,prod_one_CX_coeff]
    have hn : L.powersetCard i=∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp [hn]
  change _ * (plusProd L _).coeff i * _ = 0
  rw [z,mul_zero,zero_mul]

theorem actualH_degree_le_rank {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hc : cleanGround M) (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T) :
    (actualH M).natDegree ≤ M.eRank.toNat := by
  by_contra! h
  have H := axisBi_above_rank T ht M hg h (actualH M).natDegree
  rw [axisBi_eq_actualH (by omega) M hg hc T ht,pvToBi_coeff_diagonal,
    coeff_reflect_top _ le_rfl,coeff_natDegree] at H
  exact (leadingCoeff_ne_zero.mpr (fun z=>by simp [z] at h))
    ((mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num)))

theorem axis_diagonal_rankTop {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E=univ)
    (hc : cleanGround M) (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T) :
    let r := M.eRank.toNat
    rankTop M = (-1:ℝ)^(circuitComponentCount M) * (((axisBi T M).coeff r).coeff r) := by
  intro r
  have hn : M.E.Nonempty := by rw [hM]; exact univ_nonempty
  rw [axisBi_eq_actualH (by omega) M hM hc T ht,pvToBi_coeff_diagonal,
    coeff_reflect_top _ (actualH_degree_le_rank M hM hc T ht),
    rankTop,actualG,ite_eq_right hn.ne_empty,ite_eq_left hc,gFromH_coeff,pow_add,mul_assoc]

#print axioms axis_diagonal_rankTop
end KiwiLean.Speyer.Structure.Cells
