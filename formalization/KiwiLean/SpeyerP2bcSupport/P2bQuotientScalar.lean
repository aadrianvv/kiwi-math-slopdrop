module

public import KiwiLean.SpeyerP2bcSupport.P2bQuotientDegreeAll

@[expose] public section
namespace KiwiLean.Speyer.Structure
open KiwiLean.Speyer MvPolynomial Matroid
open scoped Classical BigOperators
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

theorem weighted_chamber_numerator_scalar
    (weight : FinOrder (n+1) → MvPolynomial (Fin (n+1)) K)
    (hdeg : ∀ s, (weight s).totalDegree ≤ n)
    (hweight : ∀ s i j, i < j → adjacent s i j →
      rename (collapse i j) (weight (flipOrder s i j)) = rename (collapse i j) (weight s)) :
    ∃ c : K, commonNumerator weight = C c * vandermonde n := by
  obtain ⟨Q,hQ⟩ := weighted_chamber_vandermonde_dvd weight hweight
  have he (a) (ha : a ∈ allEdges n) : a.1 < a.2 := (Finset.mem_filter.mp ha).2
  have hv : (vandermonde n : MvPolynomial (Fin (n+1)) K) ≠ 0 :=
    product_edgeFactor_nonzero _ he
  have hV : (vandermonde n : MvPolynomial (Fin (n+1)) K).totalDegree = (allEdges n).card :=
    ordered_edge_prod_totalDegree _ he
  have hCard (s : FinOrder (n+1)) : (pathEdges s).card = n := by simp [pathEdges]
  have hS (s : FinOrder (n+1)) : n ≤ (allEdges n).card :=
    by simpa only [hCard s] using Finset.card_le_card (pathEdges_subset s)
  have hP (s : FinOrder (n+1)) : (pathSign (K:=K) s).totalDegree = 0 := by
    have H : pathSign (K:=K) s = C (∏ k : Fin n, if s k.castSucc < s k.succ then 1 else -1) := by
      simp only [pathSign,map_prod]
      apply Finset.prod_congr rfl
      intro k _
      split <;> simp_all
    rw [H,totalDegree_C]
  have hb : (commonNumerator weight).totalDegree ≤ (allEdges n).card := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro s _
    have ht := totalDegree_mul (weight s) (pathSign s * pathComplement s)
    have hst := totalDegree_mul (pathSign (K:=K) s) (pathComplement s)
    rw [hP,zero_add] at hst
    have hp : (pathComplement (K:=K) s).totalDegree = (allEdges n).card - n := by
      rw [pathComplement,ordered_edge_prod_totalDegree,Finset.card_sdiff_of_subset (pathEdges_subset s),hCard]
      exact fun a ha => he a (Finset.mem_sdiff.mp ha).1
    have := hdeg s
    have := hS s
    omega
  by_cases hq : Q=0
  · exact ⟨0,by simp [hQ,hq]⟩
  have H := hb
  rw [hQ,totalDegree_mul_of_isDomain hv hq,hV] at H
  have HQ : Q.totalDegree = 0 := by omega
  have eq := totalDegree_eq_zero_iff_eq_C.mp HQ
  exact ⟨Q.coeff 0,(hQ.trans (congrArg (fun q => vandermonde n * q) eq)).trans (mul_comm _ _)⟩

theorem symbolicLocalWeight_degree_le (terminal : Bool) (M : Matroid (Fin (n+2))) (hG : M.E=Set.univ)
    (s : FinOrder (n+2)) (d : ℕ) (hd : d+1 ≤ M.eRank.toNat) :
    (symbolicLocalWeight terminal M d s).totalDegree ≤ n+1 := by
  have P (S : Finset (Fin (n+2))) (h : Fin (n+2) → MvPolynomial (Fin (n+2)) ℝ)
      (hh : ∀ i, (h i).totalDegree ≤ 1) : (∏ i ∈ S, h i).totalDegree ≤ S.card :=
    (MvPolynomial.totalDegree_finsetProd S h).trans (by
      simpa using Finset.sum_le_sum (s:=S) (g:=fun _ => 1) (fun i _ => hh i))
  have p (S : Finset (Fin (n+2))) :
      (∏ i ∈ S, (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ S.card :=
    P S _ fun _ => (MvPolynomial.totalDegree_X _).le
  have q (S : Finset (Fin (n+2))) :
      (∏ i ∈ S, - (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ S.card :=
    P S _ fun _ => by simp [MvPolynomial.totalDegree_X]
  rw [symbolicLocalWeight,quotientPolyWeightMode_factor,Polynomial.coeff_C_mul,prod_one_CX_coeff]
  have hQ := orderAQ_card M s
  rw [orderA_card M hG s] at hQ
  have hb : (∑ S ∈ (quotientSecondarySlots terminal M s).powersetCard d,
      ∏ i ∈ S, - (MvPolynomial.X (R:=ℝ) (s i))).totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro S hS
    exact (q S).trans (Finset.mem_powersetCard.mp hS).2.le
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
    have := p (orderQ M s)
    omega)


theorem terminal_chamber_quotient_zero_of_loop (M : Matroid (Fin (n+2))) (hg : M.E=Set.univ)
    (hc : ∀ i, ¬M.IsColoop i) (e : Fin (n+2)) (he : M.IsLoop e)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (r : ℕ) (hr : r+1 ≤ M.eRank.toNat) :
    (∑ s, (∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j)
           (true && decide (j.val=n+1))).coeff r / orderD z s) = 0 := by
  let w := symbolicLocalWeight true M r
  obtain ⟨c,H⟩ := weighted_chamber_numerator_scalar w
    (fun s => symbolicLocalWeight_degree_le true M hg s r hr) (fun s i j hij hadj => by
      have HC := congrArg (fun p => Polynomial.coeff p r)
        (quotient_mode_adjacent_collision (K:=ℝ) M s hg true (fun _ => hc) i j hij hadj)
      simp only [Polynomial.coeff_map] at HC
      exact HC)
  let a (j : Fin (n+2)) : ℝ := (j.val:ℝ) - (e.val:ℝ)
  have ha : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have H' : (i.val:ℝ) = (j.val:ℝ) := sub_left_inj.mp h
    exact_mod_cast H'
  have ae : a e = 0 := sub_self _
  have W (s : FinOrder (n+2)) : MvPolynomial.eval a (w s)=0 := by
    rw [eval_symbolicLocalWeight]
    let j := s.symm e
    have hj : s j = e := s.apply_symm_apply _
    have hb : orderBasisFlag M s j = false := by
      unfold orderBasisFlag takes zRank
      rw [hj,←M.eRk_insert_closure_eq,Set.insert_eq_of_mem (he.mem_closure _),eRk_closure_eq]
      simp
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),hj,ae,hb]
    simp [poly_quotientFactor]
  have C0 := commonNumerator_evaluate a ha w c H
  simp only [W,zero_div,Finset.sum_const_zero ] at C0
  subst c
  have S := commonNumerator_evaluate z hz w 0 H
  have Z (s : FinOrder (n+2)) :
      MvPolynomial.eval z (pathDen s) = (-1 : ℝ)^(n+1)*orderD z s := by
    simp only [pathDen,orderD,map_prod,map_sub,MvPolynomial.eval_X]
    have hp : (∏ _ : Fin (n+1), (-1:ℝ)) = (-1:ℝ)^(n+1) := by simp
    rw [←hp,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  simpa only [w,eval_symbolicLocalWeight,Z,div_mul_eq_div_div_swap,← Finset.sum_div,
    div_eq_zero_iff, pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0),or_false] using S

#print axioms terminal_chamber_quotient_zero_of_loop
#print axioms weighted_chamber_numerator_scalar
end KiwiLean.Speyer.Structure
