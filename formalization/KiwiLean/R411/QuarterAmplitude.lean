import KiwiLean.R411.QuarterGaps

/-! # The amplitude comparison through the first quarter of the orders -/
namespace KiwiLean.R411.Quarter
open Set Central Real NearLarge
open Spline (D)

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {t a b c : ℝ} {F : ℝ → ℝ}

theorem first_lower (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n) (grid : RootData n k u i) :
    0.2*k ≤ beta n k * u i := by
  have hkn : k < n := by omega
  have hb := scale_pos hkn
  have hβ : 0 < beta n k := div_pos (scale_pos (by omega)) hb
  have ha : 0 < speed n k := by unfold speed; positivity
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : 4*(k:ℝ) ≤ n := by exact_mod_cast hu
  have hus : (k:ℝ)+1 ≤ 0.26*n := by linarith
  let c := scale n k * ((k:ℝ)*(k+1)/(2*n^2))
  have hc : c ∈ Icc 0 (scale n k) := by
    refine ⟨by unfold c; positivity,mul_le_of_le_one_right hb.le ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  have hp : potential k (scale n k) (speed n k) c ≤ 0 := by
    unfold potential
    rw [sub_nonpos]
    refine le_trans (mul_le_mul_of_nonneg_left (width_bounds hb hc).2 (by positivity)) ?_
    have he := speed_eq hkn
    unfold gap at he
    unfold c
    field_simp
    linarith only [he]
  have h := node_barrier (by positivity) hb ha grid.equation grid.pos i grid.first hc hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hβ.le)
  unfold c
  rw [←mul_assoc,beta,div_mul_cancel₀ _ hb.ne',scale,Nat.cast_add,Nat.cast_one]
  have hd : 0.9*(n:ℝ)^2 ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by nlinarith
  have he : 0.4*(2*((k:ℝ)+1)+1) ≤ 0.9*(k+1) := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (k:ℝ)+1),
    mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ))]

private theorem exp_small {x : ℝ} (hx : x ≤ 0.4) : Real.exp x ≤ 1.5 := by
  apply le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (by norm_num)
  rw [←Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr (show (5:ℕ)*x ≤ (2:ℕ)*1 by push_cast; linarith)).trans ?_
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (by positivity) (show Real.exp 1 ≤ 2.719 by
    linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num)

theorem product_dilation (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) :
    0 ≤ deleted u i (u i) ∧ Real.exp (0.08*k) * deleted u i (u i) ≤ 1.5 := by
  have hd := derivative_zero (by positivity : 0 ≤ (k:ℝ)) (grid.equation 0)
  have least (j) : u i ≤ u j := by
    rcases eq_or_ne j i with rfl|hne
    · exact le_rfl
    exact (grid.first j hne).le
  obtain ⟨hl,hm,hm'⟩ := first_product (by omega : 3 ≤ n-k) grid.pos hd i least
  refine ⟨hl,?_⟩
  by_cases hs : k ≤ 5
  · have hi : deleted u i (u i) ≤ 1 := by
      apply Finset.prod_le_one₀
      · exact fun j _ => sub_nonneg.mpr ((div_le_one (grid.pos j)).mpr (least j))
      exact fun j _ => sub_le_self _ (div_nonneg (grid.pos i).le (grid.pos j).le)
    exact (mul_le_of_le_one_right (by positivity) hi).trans
      (exp_small (by linarith [show (k:ℝ) ≤ 5 by exact_mod_cast hs]))
  have h0 : 0 < ((n-k:ℕ):ℝ)-2 := by
    rw [Nat.cast_sub (by omega : k ≤ n)]
    linarith [show (100:ℝ) ≤ n by exact_mod_cast hn,show 4*(k:ℝ) ≤ n by exact_mod_cast hu]
  have h : deleted u i (u i) ≤ Real.exp (1-beta n k*u i) := by
    have he := Real.add_one_le_exp ((1-beta n k*u i)/(((n-k:ℕ):ℝ)-2))
    refine hm'.trans ((pow_le_pow_left₀ hm (le_trans (le_of_eq ?_) he) _).trans_eq ?_)
    · unfold mass; ring
    rw [←Real.exp_nat_mul,Nat.cast_sub (by omega : 2 ≤ n-k),Nat.cast_ofNat,
      mul_div_cancel₀ _ h0.ne']
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.exp (0.08*k))).trans ?_
  rw [←Real.exp_add]
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
  exact exp_small (by linarith [first_lower hn hk hu grid])

theorem amplitude_bound (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (ht : t ∈ Icc (u i) (scale n k)) :
    Real.exp (0.08*k) * |normalizedV n k t| ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  have hb := scale_pos (show k < n by omega)
  have hi := grid.pos i
  have ht' := ht.1.trans ht.2
  obtain ⟨hd,h⟩ := product_dilation hn hk hu grid
  have hV := V_le_first (by omega : k < n) hi.le (by rw [←hq,node_Q_zero grid.pos]) ht
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ Real.exp (0.08*k))).trans ?_
  have he : 0 ≤ 2-u i/scale n k := by linarith [(div_le_one hb).mpr ht']
  rw [V_at_node (by omega) grid.pos hq,abs_mul,abs_mul,abs_neg,abs_of_pos hi,abs_of_nonneg hd,
    nodeWeight,abs_of_nonneg (by positivity)]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hb.le,
    show 0 ≤ Real.exp (0.08*k) * deleted u i (u i) * u i by positivity]

theorem central_low (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (hf : IntervalAdmissible n a b F) (hl : a ≤ c) (hb : c+2 ≤ b)
    (ht : t ∈ Icc (u i) (scale n k)) :
    |sectionJet n k F c t| ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  have hkn : k < n := by omega
  have hp := scale_pos hkn
  have hi := grid.pos i
  have ht' := hi.trans_le ht.1
  obtain ⟨s,hs,hs',hδ,hz⟩ : ∃ s, u i ≤ s ∧ s ≤ t ∧ t-s ≤ 0.08*(2*scale n k-t) ∧ Q u s = 0 := by
    by_cases h : t-u i ≤ 0.08*(2*scale n k-t)
    · exact ⟨u i,le_rfl,ht.1,h,node_Q_zero grid.pos i⟩
    obtain ⟨s,hs,hz⟩ := nearby hn hu (t := t) ⟨by linarith,ht.2⟩ grid.equation
    exact ⟨s,by linarith [hs.1,ht.2],hs.2,by linarith [hs.1,ht.2],hz⟩
  have hs0 := hi.trans_le hs
  rw [hq] at hz
  have hd : 0 < D n (k+1) := by unfold D; positivity
  have hh := dilate hkn (hf.local hl hb)
    (coord_bounds hp ⟨ht'.le,ht.2⟩).1
    (show coord (scale n k) t ≤ coord (scale n k) s from
      sub_le_sub_left (div_le_div_of_nonneg_right hs' hp.le) _)
    (coord_bounds hp ⟨hs0.le,hs'.trans ht.2⟩).2
    (by unfold coord; field_simp; linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  rw [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show c+1-coord (scale n k) t = c+t/scale n k by unfold coord; ring] at hh
  refine le_trans ?_ (amplitude_bound hn hk hu grid hq ⟨hs,hs'.trans ht.2⟩)
  rw [sectionJet,normalizedV,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (abs_nonneg _)

#print axioms central_low
end KiwiLean.R411.Quarter
