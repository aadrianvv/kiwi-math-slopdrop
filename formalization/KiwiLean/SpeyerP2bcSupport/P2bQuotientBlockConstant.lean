module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualCollision
public import KiwiLean.SpeyerP2bcSupport.P2bBraidInversion

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid MvPolynomial
open scoped BigOperators Classical
variable {n : ℕ} {K : Type*} [Field K]

def quotientFactor {R : Type*} [CommRing R] (T v : R) (basis last : Bool) : R :=
  (if basis then 1 else 1+v*T)*(if last then 1 else T)

theorem quotientFactor_pair {R : Type*} [CommRing R] (T v : R) (a b l m : Bool) :
    quotientFactor T v a l * quotientFactor T v b m =
    (1+v*T)^(2-(a.toNat+b.toNat)) * T^(2-(l.toNat+m.toNat)) := by
  cases a <;> cases b <;> cases l <;> cases m <;> simp [quotientFactor] <;> ring

noncomputable def quotientWeight (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool) (v : K) :
    MvPolynomial (Fin (n+2)) K :=
  ∏ k, quotientFactor (X (s k)) (C v) (basis k) (decide (k.val=n+1))

theorem rename_quotientFactor {I J : Type*} (f : I→J) (i : I) (v : K) (b l : Bool) :
    rename f (quotientFactor (X i) (C v) b l) =
      quotientFactor (X (f i)) (C v) b l := by
  cases b <;> cases l <;> simp [quotientFactor]

theorem quotientWeight_degree_bound (s : FinOrder (n+2)) (basis : Fin (n+2) → Bool)
    (v : K) (hfirst : basis 0 = true) (i : Fin (n+2)) :
    (quotientWeight s basis v).degreeOf i ≤ (pathDen (K:=K) s).degreeOf i := by
  classical
  unfold quotientWeight
  have H (k : Fin (n+2)) :
      (quotientFactor (X (s k)) (C v) (basis k) (decide (k.val=n+1))).degreeOf i ≤
        (reducedFactor (X (s k)) (C (0:K)) (C v) (basis k) (decide (k.val=n+1))).degreeOf i := by
    generalize basis k = bb
    cases bb <;> by_cases he : k.val=n+1 <;> simp [he,quotientFactor,reducedFactor]
  calc
    _ ≤ ∑ k, (reducedFactor (X (s k)) (C (0:K)) (C v)
      (basis k) (decide (k.val=n+1))).degreeOf i :=
      (degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum (fun k _=>H k))
    _ ≤ _ := by
      let k := s.symm i
      have hk : s k = i := s.apply_symm_apply i
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · have H := reducedFactor_degree_bound i (s k) (0:K) v (basis k) (decide (k.val=n+1))
        rw [hk] at H ⊢
        simp only [ite_true] at H
        by_cases h : basis k || decide (k.val=n+1)
        · rw [ite_eq_left h] at H
          exact H.trans (pathDegree_ge_one (K:=K) s i)
        · rw [ite_eq_right h] at H
          have hn : k.val ≠ n+1 := by intro h'; simp [h'] at h
          have hp : k ≠ 0 := by intro h'; simp [h',hfirst] at h
          have hlo : 0 < k.val := by by_contra! hh; apply hp; exact Fin.ext (by change k.val=0; omega)
          have hhi : k.val < n+1 := by have H := k.isLt; omega
          exact H.trans (hk ▸ pathDegree_ge_two (K:=K) s k hlo hhi)
      · intro j _ hj
        have H := reducedFactor_degree_bound i (s j) (0:K) v (basis j) (decide (j.val=n+1))
        have hj' : i ≠ s j := fun he => hj (s.injective (he.symm.trans hk.symm))
        simpa only [hj',ite_false,Nat.le_zero] using H

theorem quotientWeight_slot_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
     (k : Fin (n+1)) (v : K)
    (f : Fin (n+2) → Fin (n+2)) (hf : f (s k.castSucc)=f (s k.succ)) :
    rename f (quotientWeight s (orderBasisFlag M s) v) =
      rename f (quotientWeight (flipOrder s (s k.castSucc) (s k.succ))
        (orderBasisFlag M (flipOrder s (s k.castSucc) (s k.succ))) v) := by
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
  change rename f (quotientWeight s (orderBasisFlag M s) v) =
    rename f (quotientWeight s' (orderBasisFlag M s') v)
  simp only [quotientWeight,map_prod,rename_quotientFactor]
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
  · change quotientFactor (X (f i)) (C v) (orderBasisFlag M s a) _ *
      quotientFactor (X (f j)) (C v) (orderBasisFlag M s b) _ = _
    rw [ha,hb,← hf,hA,hB,hA',hB']
    rw [quotientFactor_pair,quotientFactor_pair,adjacent_takes_sum]

theorem quotientWeight_adjacent_collision (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
     (v : K)
    (i j : Fin (n+2)) (hij : i<j) (hadj : adjacent s i j) :
    rename (collapse i j) (quotientWeight (flipOrder s i j) (orderBasisFlag M (flipOrder s i j)) v) =
      rename (collapse i j) (quotientWeight s (orderBasisFlag M s) v) := by
  have hh : collapse i j i = collapse i j j := by simp [collapse,hij.ne.symm]
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp ((pathEdges_iff_adjacent s i j hij).mpr hadj)
  have he : pathEdge s k = (i,j) := hk
  rcases (pathEdge_eq_pair_iff s k i j hij).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have H := quotientWeight_slot_collision M s k v (collapse i j)
      (by rw [h₁,h₂]; exact hh)
    simpa only [h₁,h₂] using H.symm
  · have H := quotientWeight_slot_collision M s k v (collapse i j)
      (by rw [h₁,h₂]; exact hh.symm)
    simpa only [h₁,h₂,flipOrder,Equiv.swap_comm j i] using H.symm

theorem quotient_chamber_sum_constant [CharZero K] (M : Matroid (Fin (n+2)))
    (hN : ∀ i, M.IsNonloop i) (v : K) :
    ∃ c : K, commonNumerator (fun s => quotientWeight s (orderBasisFlag M s) v) =
      C c * vandermonde (n+1) := by
  apply weighted_chamber_sum_constant
  · intro s
    exact quotientWeight_degree_bound s _ v (orderBasisFlag_first M s hN)
  · intro s i j h
    exact quotientWeight_adjacent_collision M s v i j h


open Filter
open scoped Topology

noncomputable def quotientRatioAt (a b : ℕ) (t : ℝ) : ℝ :=
  if a < b then 1/(1-t^(b-a)) else t^(a-b)/(t^(a-b)-1)

theorem quotientRatioAt_zero (a b : ℕ) (h : a≠b) :
    quotientRatioAt a b 0 = if a<b then 1 else 0 := by
  by_cases lt : a<b
  · have H : b-a ≠ 0 := by omega
    simp [quotientRatioAt,lt,H]
  · have H : a-b ≠ 0 := by omega
    simp [quotientRatioAt,lt,H]

theorem quotientRatioAt_continuous (a b : ℕ) (h : a≠b) :
    ContinuousAt (quotientRatioAt a b) 0 := by
  unfold quotientRatioAt
  by_cases lt : a<b
  · have H : b-a ≠ 0 := by omega
    simp only [ite_eq_left lt]
    exact continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow _)) (by simp [H])
  · have H : a-b ≠ 0 := by omega
    simp only [ite_eq_right lt]
    exact (continuousAt_id.pow _).div ((continuousAt_id.pow _).sub continuousAt_const) (by simp [H])

theorem quotientRatioAt_eq (a b : ℕ) (h : a≠b) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    quotientRatioAt a b t = 1/(1-t^(b+1)/t^(a+1)) := by
  have hn (k : ℕ) : t^k ≠ 0 := pow_ne_zero _ (ne_of_gt ht)
  by_cases lt : a<b
  · rw [quotientRatioAt,ite_eq_left lt]
    have E : b+1 = a+1+(b-a) := by omega
    conv_rhs => rw [E,pow_add,mul_div_cancel_left₀ _ (hn _)]
  · rw [quotientRatioAt,ite_eq_right lt]
    have E : a+1 = b+1+(a-b) := by omega
    have H : t^(a-b) ≠ 1 := ne_of_lt (pow_lt_one₀ ht.le ht' (by omega))
    have L : t^(b+1)/t^(a+1) = 1/t^(a-b) := by
      have Z : t^(a+1) = t^(b+1)*t^(a-b) := by rw [←pow_add,←E]
      rw [Z]
      simpa only [mul_one] using mul_div_mul_left (1:ℝ) (t^(a-b)) (hn (b+1))
    rw [L]
    field_simp [hn,H]

/-- The quotient chamber sum of a loopless matroid, with no coloop restriction. -/
theorem quotient_chamber_loopless_value (M : Matroid (Fin (n+2)))
    (hN : ∀ i, M.IsNonloop i) (v : ℝ)
    (T : Fin (n+2) → ℝ) (hT : Function.Injective T) :
    (∑ s, eval T (quotientWeight s (orderBasisFlag M s) v) / eval T (pathDen s)) = 1 := by
  obtain ⟨c,hc⟩ := quotient_chamber_sum_constant M hN v
  have evalConst (Z : Fin (n+2)→ℝ) (hZ : Function.Injective Z) :
      (∑ s, eval Z (quotientWeight s (orderBasisFlag M s) v) / eval Z (pathDen s)) = c :=
    commonNumerator_evaluate Z hZ _ c hc
  rw [evalConst _ hT]
  let R (s : FinOrder (n+2)) (t : ℝ) :=
    (∏ k : Fin (n+1), quotientRatioAt (s k.castSucc).val (s k.succ).val t) *
    (∏ i : Fin (n+2), if orderBasisFlag M s i then 1 else 1+v*t^((s i).val+1))
  have contR (s : FinOrder (n+2)) : ContinuousAt (R s) 0 := by
    apply ContinuousAt.mul
    · exact tendsto_finsetProd _ (fun k _=>quotientRatioAt_continuous _ _
        (fun h => Fin.castSucc_lt_succ.ne (s.injective (Fin.ext h))))
    · apply tendsto_finsetProd
      intro i _
      cases h : orderBasisFlag M s i
      · exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow _))
      · exact continuousAt_const
  have Z (s : FinOrder (n+2)) : R s 0 = if s=Equiv.refl _ then 1 else 0 := by
    have num : (∏ i : Fin (n+2), if orderBasisFlag M s i then (1:ℝ)
        else 1+v*0^((s i).val+1)) = 1 := by
      exact Finset.prod_eq_one (fun i _=>by simp [zero_pow (Nat.succ_ne_zero _)])
    change _ * _ = _
    rw [num,mul_one]
    by_cases h : s=Equiv.refl _
    · subst s
      rw [ite_eq_left rfl]
      apply Finset.prod_eq_one
      intro k _
      rw [quotientRatioAt_zero _ _ (by simp)]
      exact ite_eq_left (by simp)
    · rw [ite_eq_right h]
      obtain ⟨k,hk⟩ := Cells.adjacent_inversion_of_different s (Equiv.refl _) h
      have hh : (s k.succ).val < (s k.castSucc).val := hk
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      rw [quotientRatioAt_zero _ _ (by omega),ite_eq_right (by omega)]
  have sumZ : ∑ s, R s 0 = 1 := by simp [Z]
  have sumC : ContinuousAt (fun t => ∑ s, R s t) 0 :=
    tendsto_finsetSum _ (fun i _ => contR i)
  have heq : ∀ᶠ t : ℝ in 𝓝[Set.Ioo 0 1] 0, (∑ s, R s t) = c := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0<t := ht.1
    have ht1 : t<1 := ht.2
    let T₀ (i : Fin (n+2)) := t^(i.val+1)
    have hne (i : Fin (n+2)) : T₀ i ≠ 0 := pow_ne_zero _ (ne_of_gt ht0)
    have hT₀ : Function.Injective T₀ := by
      intro i j he
      apply Fin.ext
      exact Nat.add_right_cancel ((pow_right_injective₀ ht0 (ne_of_lt ht1)) he)
    rw [← evalConst T₀ hT₀]
    apply Finset.sum_congr rfl
    intro s _
    have D (k : Fin (n+1)) : (s k.castSucc).val ≠ (s k.succ).val :=
      fun h => Fin.castSucc_lt_succ.ne (s.injective (Fin.ext h))
    have E (k : Fin (n+1)) :
        1/(1-T₀ (s k.succ)/T₀ (s k.castSucc)) =
        T₀ (s k.castSucc)/(T₀ (s k.castSucc)-T₀ (s k.succ)) := by
      have H : 1-T₀ (s k.succ)/T₀ (s k.castSucc) =
          (T₀ (s k.castSucc)-T₀ (s k.succ))/T₀ (s k.castSucc) := by
        field_simp [hne]
      rw [H,one_div_div]
    simp only [R,quotientRatioAt_eq _ _ (D _) _ ht0 ht1]
    change _ = _
    unfold quotientWeight pathDen
    simp only [map_prod,quotientFactor,map_mul,map_sub,eval_X]
    have fac : ∀ i : Fin (n+2),
        eval T₀ (if orderBasisFlag M s i then 1 else 1+C v*X (s i)) =
          if orderBasisFlag M s i then 1 else 1+v*T₀ (s i) := by
      intro i; split <;> simp
    have slot : ∀ i : Fin (n+2), eval T₀ (if i.val=n+1 then 1 else X (s i)) =
        if i.val=n+1 then 1 else T₀ (s i) := by
      intro i; split <;> simp
    simp only [fac,slot,decide_eq_true_eq]
    rw [Finset.prod_mul_distrib]
    have slots : (∏ i : Fin (n+2), if i.val=n+1 then 1 else T₀ (s i)) =
        ∏ k : Fin (n+1), T₀ (s k.castSucc) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last,ite_true,mul_one]
      exact Finset.prod_congr rfl (fun k _=>ite_eq_right k.isLt.ne)
    rw [slots,mul_div_assoc,← Finset.prod_div_distrib]
    have EE : (∏ k : Fin (n+1), 1/(1-T₀ (s k.succ)/T₀ (s k.castSucc))) =
        ∏ k : Fin (n+1), T₀ (s k.castSucc)/(T₀ (s k.castSucc)-T₀ (s k.succ)) :=
      Finset.prod_congr rfl (fun k _=>E k)
    change (∏ k : Fin (n+1), 1/(1-T₀ (s k.succ)/T₀ (s k.castSucc))) * _ = _
    rw [EE,mul_comm]
  have ntr : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 0) := by
    exact mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]; simp)
  have L := sumC.continuousWithinAt (s:=Set.Ioo (0:ℝ) 1)
  have R' : Tendsto (fun t => ∑ s, R s t) (𝓝[Set.Ioo (0:ℝ) 1] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq)
  exact (tendsto_nhds_unique L R').symm.trans sumZ

#print axioms quotient_chamber_sum_constant
#print axioms quotient_chamber_loopless_value
end KiwiLean.Speyer.Structure
