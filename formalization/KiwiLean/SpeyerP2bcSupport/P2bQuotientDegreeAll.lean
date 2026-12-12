module

public import KiwiLean.SpeyerP2bcSupport.P2bBlockQuotient
public import KiwiLean.SpeyerP2bcSupport.QuotientDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure
open KiwiLean.Speyer MvPolynomial Matroid
open scoped BigOperators Classical
variable {n : ℕ} {K : Type*} [Field K]
noncomputable def quotientPolyWeightMode (terminal : Bool) (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool) :
    Polynomial (MvPolynomial (Fin (n+2)) K) :=
  ∏ k, poly_quotientFactor (X (s k)) (basis k) (terminal && decide (k.val=n+1))

theorem quotient_mode_slot_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (terminal : Bool) (hC : terminal = true → ∀ i, ¬M.IsColoop i) (k : Fin (n+1))
    (f : Fin (n+2) → Fin (n+2)) (hf : f (s k.castSucc)=f (s k.succ)) :
    Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeightMode terminal s (orderBasisFlag M s)) =
      Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeightMode terminal (flipOrder s (s k.castSucc) (s k.succ))
        (orderBasisFlag M (flipOrder s (s k.castSucc) (s k.succ)))) := by
  let a := k.castSucc
  let b := k.succ
  let i := s a
  let j := s b
  let s' := flipOrder s i j
  have hab : a ≠ b := Fin.castSucc_lt_succ.ne
  have ha : s' a = j := by dsimp only [s',i,j]; rw [flipOrder_apply,Equiv.swap_apply_left]
  have hb : s' b = i := by dsimp only [s',i,j]; rw [flipOrder_apply,Equiv.swap_apply_right]
  have hap : atPos s i = a.val := by simp [i,atPos]
  have hbp : atPos s j = b.val := by simp [j,atPos]
  have hn : atPos s i+1 = atPos s j := by rw [hap,hbp]; rfl
  have hpre : orderPrefixSet s' a.val = orderPrefixSet s a.val :=
    orderPrefix_flip_near s hn _ (by rw [hbp]; exact Nat.ne_of_lt (by exact Nat.lt_succ_self _))
  have hsuc : orderPrefixSet s b.val = insert i (orderPrefixSet s a.val) := orderPrefix_succ s a
  have hsuc' : orderPrefixSet s' b.val = insert j (orderPrefixSet s a.val) := by
    rw [show b.val = a.val+1 from rfl,orderPrefix_succ,ha,hpre]
  let U := orderPrefixSet s a.val
  have hA : orderBasisFlag M s a = takes M U i := rfl
  have hB : orderBasisFlag M s b = takes M (insert i U) j := by
    unfold orderBasisFlag
    rw [hsuc]
  have hA' : orderBasisFlag M s' a = takes M U j := by
    unfold orderBasisFlag
    rw [hpre,ha]
  have hB' : orderBasisFlag M s' b = takes M (insert j U) i := by
    unfold orderBasisFlag
    rw [hsuc',hb]
  have last (t : FinOrder (n+2)) (p : Fin (n+2)) :
      (terminal && decide (p.val=n+1)) = true → orderBasisFlag M t p = false := by
    intro hp
    have both : terminal = true ∧ decide (p.val=n+1) = true := by simpa using hp
    obtain ⟨ht,hp⟩ := both
    have H := of_decide_eq_true hp
    have hp' : p=Fin.last (n+1) := Fin.ext H
    rw [hp']
    exact orderBasisFlag_last M t hG (hC ht)
  change Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeightMode terminal s (orderBasisFlag M s)) =
    Polynomial.map (rename (R:=K) f).toRingHom (quotientPolyWeightMode terminal s' (orderBasisFlag M s'))
  simp only [quotientPolyWeightMode,Polynomial.map_prod,poly_rename_quotientFactor]
  apply prod_eq_of_pair a b hab
  · intro l hla hlb
    have hsL : s' l = s l := by
      change Equiv.swap i j (s l) = _
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hla (s.injective h)) (fun h => hlb (s.injective h))]
    have hpre' : orderPrefixSet s' l.val = orderPrefixSet s l.val :=
      orderPrefix_flip_near s hn _ (by rw [hbp]; exact fun h => hlb (Fin.ext h))
    have hflag : orderBasisFlag M s' l = orderBasisFlag M s l := by
      unfold orderBasisFlag
      rw [hsL,hpre']
    rw [hsL,hflag]
  · change poly_quotientFactor (X (f i)) (orderBasisFlag M s a) _ *
      poly_quotientFactor (X (f j)) (orderBasisFlag M s b) _ = _
    rw [ha,hb,← hf,hA,hB,hA',hB']
    exact adjacent_quotientFactor_collision M U i j (X (f i))
      _ _ _ _ rfl (fun h => hA ▸ last s a h) (fun h => hB ▸ last s b h)
      (fun h => hA' ▸ last s' a h) (fun h => hB' ▸ last s' b h)

theorem quotient_mode_adjacent_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (hG : M.E = Set.univ) (terminal : Bool) (hC : terminal = true → ∀ i, ¬M.IsColoop i)
    (i j : Fin (n+2)) (hij : i<j) (hadj : adjacent s i j) :
    Polynomial.map (rename (R:=K) (collapse i j)).toRingHom (quotientPolyWeightMode terminal (flipOrder s i j) (orderBasisFlag M (flipOrder s i j))) =
      Polynomial.map (rename (R:=K) (collapse i j)).toRingHom (quotientPolyWeightMode terminal s (orderBasisFlag M s)) := by
  have hh : collapse i j i = collapse i j j := by simp [collapse,hij.ne.symm]
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp ((pathEdges_iff_adjacent s i j hij).mpr hadj)
  have he : pathEdge s k = (i,j) := hk
  rcases (pathEdge_eq_pair_iff s k i j hij).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have H := quotient_mode_slot_collision (K:=K) M s hG terminal hC k (collapse i j)
      (by rw [h₁,h₂]; exact hh)
    simpa only [h₁,h₂] using H.symm
  · have H := quotient_mode_slot_collision (K:=K) M s hG terminal hC k (collapse i j)
      (by rw [h₁,h₂]; exact hh.symm)
    simpa only [h₁,h₂,flipOrder,Equiv.swap_comm j i] using H.symm



noncomputable def quotientSecondarySlots (terminal : Bool) (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    Finset (Fin (n+2)) :=
  (orderQ M s).filter (fun j => ¬(terminal = true ∧ j.val = n+1))

theorem quotientPolyWeightMode_factor (terminal : Bool) (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    quotientPolyWeightMode (K:=ℝ) terminal s (orderBasisFlag M s) =
      Polynomial.C (∏ k ∈ orderQ M s, MvPolynomial.X (s k)) *
        ∏ k ∈ quotientSecondarySlots terminal M s, (1 + Polynomial.C (-MvPolynomial.X (s k)) * Polynomial.X) := by
  rw [quotientPolyWeightMode,map_prod]
  rw [quotientSecondarySlots,Finset.prod_filter, ← Finset.prod_mul_distrib, orderQ, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  cases terminal <;> cases hb : orderBasisFlag M s k <;> by_cases hl : k.val=n+1 <;> simp [poly_quotientFactor,hl] <;> ring

noncomputable def symbolicLocalWeight (terminal : Bool) (M : Matroid (Fin (n+2))) (d : ℕ)
    (s : FinOrder (n+2)) : MvPolynomial (Fin (n+2)) ℝ :=
  (quotientPolyWeightMode terminal s (orderBasisFlag M s)).coeff d

theorem symbolicLocalWeight_degree (terminal : Bool) (M : Matroid (Fin (n+2))) (hG : M.E=Set.univ)
    (s : FinOrder (n+2)) (d : ℕ) (hd : d+1 < M.eRank.toNat) :
    (symbolicLocalWeight terminal M d s).totalDegree < n+1 := by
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
  exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by
    have := p (orderQ M s)
    omega)

theorem eval_symbolicLocalWeight (terminal : Bool) (M : Matroid (Fin (n+2))) (d : ℕ)
    (s : FinOrder (n+2)) (z : Fin (n+2) → ℝ) :
    MvPolynomial.eval z (symbolicLocalWeight terminal M d s) =
      (∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j) (terminal && decide (j.val=n+1))).coeff d := by
  rw [symbolicLocalWeight,←Polynomial.coeff_map,quotientPolyWeightMode,Polynomial.map_prod]
  apply congrArg (fun p : Polynomial ℝ => p.coeff d)
  apply Finset.prod_congr rfl
  intro j _
  cases terminal <;> cases orderBasisFlag M s j <;> by_cases H : j.val=n+1 <;> simp [poly_quotientFactor,H]

theorem local_chamber_quotient_zero_below_top (terminal : Bool) (M : Matroid (Fin (n+2)))
    (hG : M.E=Set.univ) (hC : terminal=true → ∀ i, ¬M.IsColoop i)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) (hd : d+1 < M.eRank.toNat) :
    (∑ s, (∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j)
           (terminal && decide (j.val=n+1))).coeff d / orderD z s) = 0 := by
  have H := weighted_chamber_numerator_zero (symbolicLocalWeight terminal M d)
    (fun s => symbolicLocalWeight_degree terminal M hG s d hd) (fun s i j hij hadj => by
      have HC := congrArg (fun p => Polynomial.coeff p d)
          (quotient_mode_adjacent_collision (K:=ℝ) M s hG terminal hC i j hij hadj)
      simp only [Polynomial.coeff_map] at HC
      exact HC)
  have S := commonNumerator_evaluate z hz (symbolicLocalWeight terminal M d) 0 (by simpa using H)
  have he (s : FinOrder (n+2)) :
      MvPolynomial.eval z (pathDen s) = (-1 : ℝ)^(n+1)*orderD z s := by
    simp only [pathDen,orderD,map_prod,map_sub,MvPolynomial.eval_X]
    have hp : (∏ _ : Fin (n+1), (-1:ℝ)) = (-1:ℝ)^(n+1) := by simp
    rw [←hp,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  simpa only [eval_symbolicLocalWeight,he,div_mul_eq_div_div_swap,← Finset.sum_div,
    div_eq_zero_iff, pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0),or_false] using S

theorem Cells.localQuotientPoly_coeff_zero_below_top {m : ℕ} (M : Matroid (Fin (m+1)))
    (hG : M.E=Set.univ) (z : Fin (m+1) → ℝ) (hz : Function.Injective z)
    (terminal : Bool) (hc : terminal=true → ∀ i, ¬M.IsColoop i) (d : ℕ) (hd : d+1 < M.eRank.toNat) :
    (Cells.localQuotientPoly M z terminal).coeff d = 0 := by
  cases m with
  | zero =>
    have H := M.eRank_le_encard_ground
    rw [hG,Set.encard_univ] at H
    have H1 : M.eRank.toNat ≤ 1 := by simpa using ENat.toNat_le_toNat H (by simp)
    omega
  | succ n =>
    rw [Cells.localQuotientPoly,Polynomial.finsetSum_coeff]
    have H := local_chamber_quotient_zero_below_top terminal M hG hc z hz d hd
    refine (Finset.sum_congr rfl (fun s _ => ?_)).trans H
    rw [Polynomial.coeff_C_mul,adjacentDenom_ofFn,div_eq_mul_inv,mul_comm]
    rfl

#print axioms Cells.localQuotientPoly_coeff_zero_below_top
#print axioms quotient_mode_adjacent_collision
#print axioms local_chamber_quotient_zero_below_top
end KiwiLean.Speyer.Structure
