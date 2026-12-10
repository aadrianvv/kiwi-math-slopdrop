import KiwiLean.Wave51_2ForestSupport.WeightReplacement

namespace KiwiLean.Wave51_2

open Filter Topology

noncomputable def degreeTail (φ : ℤ → ℝ) (n m j : ℕ) (δ : ℝ) : ℝ := by
  classical
  exact (∑ w : SizeClass n m, if δ*n ≤ (w.val.count ((j : ℤ)-1) : ℝ)
    then wordWeight φ w.val else 0) / partitionZ φ n m

theorem degree_tail_bound (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1)
    (hz : ZeroRadius φ) (m j : ℕ) (hm : 0 < m) (hj : 0 < j) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, degreeTail φ n m j δ ≤ Real.exp (-(n : ℝ)) := by
  classical
  let c := 2*(Real.log 4 + 1)/δ
  have hc : 0 < c := by unfold c; positivity
  let B := Real.exp c
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨d,hd,hboost⟩ := existence_boost_degree φ hnn hz j hj B hB.le
  have hd0 : 0 < d := by omega
  have hlarge : ∀ᶠ n : ℕ in atTop, (2*(d : ℝ))/δ ≤ n :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hn hn0
  let Z := partitionZ φ n m
  have hz0 : 0 ≤ Z := Finset.sum_nonneg (fun w _ => wordWeight_nonneg φ hnn w.val)
  by_cases hZ : Z = 0
  · have HZ : partitionZ φ n m = 0 := hZ
    unfold degreeTail
    rw [HZ,div_zero]
    positivity
  have hZpos : 0 < Z := lt_of_le_of_ne hz0 (Ne.symm hZ)
  have hc4 : 0 < ((4:ℝ)^n) := by positivity
  have H (w : SizeClass n m) :
      (if δ*n ≤ (w.val.count ((j : ℤ)-1) : ℝ) then wordWeight φ w.val else 0)
        ≤ Real.exp (-(n : ℝ)) * Z / 4^n := by
    split_ifs with hw
    · let k := w.val.count ((j : ℤ)-1)
      let q := k / d
      have hq : q*d ≤ k := Nat.div_mul_le_self k d
      have hfrac : (δ*n)/2 ≤ (q*d : ℕ) := by
        have hRem := Nat.mod_lt k hd0
        have hQR := Nat.mod_add_div k d
        have hcast : ((k % d : ℕ) : ℝ) + (d : ℝ)*(q : ℝ) = k := by exact_mod_cast hQR
        have hrem : ((k % d : ℕ) : ℝ) < d := by exact_mod_cast hRem
        have hbig := (div_le_iff₀ hδ).mp hn
        push_cast
        change δ * ↑n ≤ ↑k at hw
        nlinarith
      have hb := boosted_word_le_partition φ hnn h0 hm (by omega) w j d q hj hd.le hq B hB.le hboost
      have h4n : (4 : ℝ)^n = Real.exp ((n : ℝ)*Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      have hExp : (4 : ℝ)^n * Real.exp (n : ℝ) ≤ B^(q*d) := by
        rw [h4n,← Real.exp_add,show B = Real.exp c from rfl, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have HH := mul_le_mul_of_nonneg_right hfrac hc.le
        have he : δ*c = 2*(Real.log 4 + 1) := by dsimp [c]; field_simp
        have Heq : (δ*(n : ℝ)/2)*c = (n : ℝ)*Real.log 4 + n := by
          calc
            _ = (n : ℝ)*(δ*c)/2 := by ring
            _ = _ := by rw [he]; ring
        rw [Heq] at HH
        exact HH
      have hW := wordWeight_nonneg φ hnn w.val
      have H1 := (mul_le_mul_of_nonneg_right hExp hW).trans hb
      apply (le_div_iff₀ hc4).2
      have he : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      calc
        _ = Real.exp (-(n : ℝ)) * (((4 : ℝ)^n * Real.exp (n : ℝ)) * wordWeight φ w.val) := by
          calc
            _ = (Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) * (wordWeight φ w.val * (4 : ℝ)^n) := by rw [he,one_mul]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H1 (Real.exp_pos _).le
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le hz0) hc4.le
  unfold degreeTail
  change _ / Z ≤ _
  apply (div_le_iff₀ hZpos).2
  calc
    _ ≤ ∑ _w : SizeClass n m, (Real.exp (-(n : ℝ)) * Z / 4^n) :=
      Finset.sum_le_sum (fun w _ => H w)
    _ = (Nat.card (SizeClass n m) : ℝ) * (Real.exp (-(n : ℝ)) * Z / 4^n) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ (4^n : ℝ) * (Real.exp (-(n : ℝ)) * Z / 4^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast sizeClass_card_bound n m
    _ = _ := by field_simp

theorem leaf_deficit_single (K : ℕ) (a : ℤ) (ha : -1 ≤ a) :
    (K+1 : ℝ) * (1-(if a = -1 then 1 else 0)) ≤
      (K+1 : ℝ) * (∑ j ∈ Finset.range K, if a = (j : ℤ) then (1 : ℝ) else 0) +
      (a+1 : ℝ) := by
  have Hsum : 0 ≤ ∑ j ∈ Finset.range K, if a = (j : ℤ) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hk : 0 ≤ (K+1 : ℝ) := by positivity
  have hx : 0 ≤ (a+1 : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a+1 by omega)
  by_cases he : a = -1
  · simp [he]
  · have hNon : 0 ≤ a := by omega
    rw [ite_eq_right he, sub_zero,mul_one]
    by_cases h : a < K
    · let j := a.toNat
      have hj : j < K := by omega
      have heq : a = (j : ℤ) := (Int.toNat_of_nonneg hNon).symm
      have H : 1 ≤ ∑ k ∈ Finset.range K, if a = (k : ℤ) then (1 : ℝ) else 0 := by
        have L := Finset.single_le_sum (f := fun k : ℕ => if a = (k : ℤ) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hj)
        rwa [ite_eq_left heq] at L
      have := mul_le_mul_of_nonneg_left H hk
      linarith
    · have h' : (K : ℝ) ≤ a := by exact_mod_cast (by omega : (K : ℤ) ≤ a)
      have := mul_nonneg hk Hsum
      linarith

theorem leaf_deficit_bound (K : ℕ) (w : List ℤ) (hw : ∀ a ∈ w, -1 ≤ a) :
    (K+1 : ℝ) * ((w.length : ℝ) - (w.count (-1) : ℝ)) ≤
      (K+1 : ℝ) * (∑ j ∈ Finset.range K, (w.count (j : ℤ) : ℝ)) +
      (w.sum : ℝ) + w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have H := leaf_deficit_single K a (hw a (by simp))
    have IH := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hc (b : ℤ) : ((a::w).count b : ℝ) = (w.count b : ℝ) + if a = b then 1 else 0 := by
      by_cases h : a = b <;> simp [h]
    simp only [List.length_cons,List.sum_cons,Nat.cast_succ,Int.cast_add,hc,Finset.sum_add_distrib]
    linarith

open Filter Topology

noncomputable def weightedPr (φ : ℤ → ℝ) (n m : ℕ) (p : SizeClass n m → Prop) : ℝ := by
  classical
  exact (∑ w : SizeClass n m, if p w then wordWeight φ w.val else 0) / partitionZ φ n m

theorem weightedPr_nonneg (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (n m : ℕ)
    (p : SizeClass n m → Prop) :
    0 ≤ weightedPr φ n m p := by
  classical
  unfold weightedPr partitionZ
  exact div_nonneg
    (Finset.sum_nonneg (fun _ _ => by split_ifs; exacts [wordWeight_nonneg φ hnn _, le_rfl]))
    (Finset.sum_nonneg (fun _ _ => wordWeight_nonneg φ hnn _))

theorem weightedPr_union_le (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (n m : ℕ)
    {α : Type} (s : Finset α) (p : SizeClass n m → Prop)
    (q : α → SizeClass n m → Prop) (h : ∀ w, p w → ∃ j ∈ s, q j w) :
    weightedPr φ n m p ≤ ∑ j ∈ s, weightedPr φ n m (q j) := by
  classical
  unfold weightedPr
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => wordWeight_nonneg φ hnn _))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  split_ifs with hp
  · obtain ⟨j,hj,hq⟩ := h w hp
    have H := Finset.single_le_sum (f := fun k => if q k w then wordWeight φ w.val else 0)
      (fun _ _ => by split_ifs; exacts [wordWeight_nonneg φ hnn _, le_rfl]) hj
    rwa [ite_eq_left hq] at H
  · exact Finset.sum_nonneg (fun _ _ => by split_ifs; exacts [wordWeight_nonneg φ hnn _, le_rfl])

theorem leaf_deficit_union (ε : ℝ) (hε : 0 < ε) (K : ℕ) (hK : 2/ε < (K : ℝ))
    {n m : ℕ} (hn : 0 < n) (w : SizeClass n m) (h : ε*n ≤ (n : ℝ)-(w.val.count (-1) : ℝ)) :
    ∃ j ∈ Finset.range K, (ε / (2*(K+1 : ℝ)))*n ≤ (w.val.count (j : ℤ) : ℝ) := by
  by_contra! hno
  have H := leaf_deficit_bound K w.val w.property.2.1
  have hS := w.property.2.2.1
  rw [w.property.1,hS] at H
  push_cast at H
  let δ := ε / (2*(K+1 : ℝ))
  have hKb : (0 : ℝ) < (K+1 : ℝ) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ j ∈ Finset.range K, (w.val.count (j : ℤ) : ℝ)) ≤ ε / 2 * n := by
    calc
      _ ≤ ∑ _j ∈ Finset.range K, δ*n := Finset.sum_le_sum (fun j hj => (hno j hj).le)
      _ = ((K : ℝ)*δ)*n := by simp [mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hN.le
        have hδK : (K+1 : ℝ) * δ = ε/2 := by dsimp [δ]; field_simp
        nlinarith
  have h2 := (div_lt_iff₀ hε).mp hK
  have Hlow := mul_le_mul_of_nonneg_left h hKb.le
  have Hhigh := mul_le_mul_of_nonneg_left hsum hKb.le
  have Hstrict : (n : ℝ) < ((K+1 : ℝ)*(ε/2))*n := by
    have Hk : 1 < (K+1 : ℝ)*(ε/2) := by nlinarith
    simpa using mul_lt_mul_of_pos_right Hk hN
  have hM : (0 : ℝ) ≤ m := by positivity
  nlinarith

theorem leaf_deficit_concentration (φ : ℤ → ℝ) (hnn : ∀ a, 0 ≤ φ a) (h0 : φ (-1) = 1)
    (hz : ZeroRadius φ) (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => weightedPr φ n m (fun w => ε*n ≤ (n : ℝ)-(w.val.count (-1) : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  let δ := ε / (2*(K+1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have Hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range K, degreeTail φ n m (j+1) δ ≤ Real.exp (-(n : ℝ)) :=
    (eventually_all_finset (Finset.range K)).2 (fun j _ => degree_tail_bound φ hnn h0 hz m (j+1) hm (by omega) δ hδ)
  have Hbound : ∀ᶠ n : ℕ in atTop, weightedPr φ n m (fun w => ε*n ≤ (n : ℝ)-(w.val.count (-1) : ℝ))
      ≤ (K : ℝ) * Real.exp (-(n : ℝ)) := by
    filter_upwards [Hev,eventually_ge_atTop 1] with n he hn
    have H :
        weightedPr φ n m (fun w => ε*n ≤ (n : ℝ)-(w.val.count (-1) : ℝ)) ≤
          ∑ j ∈ Finset.range K, degreeTail φ n m (j+1) δ := by
      have hh := weightedPr_union_le φ hnn n m (Finset.range K)
        (fun w => ε*n ≤ (n : ℝ)-(w.val.count (-1) : ℝ))
        (fun j w => δ*n ≤ (w.val.count ((j : ℤ)) : ℝ))
        (fun w hw => leaf_deficit_union ε hε K hK (by omega) w hw)
      simpa only [degreeTail,weightedPr,Nat.cast_succ,add_sub_cancel_right] using hh
    exact H.trans (by simpa using Finset.sum_le_sum he)
  have hLim : Tendsto (fun n : ℕ => (K : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using H.const_mul (K : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall (fun n => weightedPr_nonneg φ hnn n m _)) Hbound

end KiwiLean.Wave51_2
