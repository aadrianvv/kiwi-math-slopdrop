import KiwiLean.R411.NodalValues

/-! # The amplitude at Chebyshev stationary points

The normalized kth-order energy is nonincreasing up to the midpoint.
At the first stationary point the deleted product offsets the cost
of the local dilation used for lower derivative orders.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Set Real NearLarge

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {s t : ℝ}

def amplitude (n k : ℕ) (t : ℝ) :=
  normalizedV n k t ^ 2 + width (scale n k) t / (2*k+1) * normalizedQ n k t ^ 2

theorem amplitude_deriv (hk : k < n) (t : ℝ) :
    HasDerivAt (amplitude n k)
      (-4*k*coord (scale n k) t*normalizedQ n k t^2/(2*k+1)) t := by
  have hd : DifferentiableAt ℝ (normalizedQ n k) t :=
    ((chebJet_deriv n k (k+1) t).div_const _).differentiableAt
  have h := ((normalizedV_deriv hk t).pow 2).add
    (((width_deriv (scale n k) t).div_const (2*k+1)).mul (hd.hasDerivAt.pow 2))
  convert h using 1
  · rfl
  rw [V_identity hk]
  norm_num
  field_simp
  ring

theorem amplitude_anti (hk : k < n) : AntitoneOn (amplitude n k) (Icc 0 (scale n k)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (scale n k))
  · exact fun t _ => (amplitude_deriv hk t).continuousAt.continuousWithinAt
  · exact fun t _ => (amplitude_deriv hk t).differentiableAt.differentiableWithinAt
  intro t ht
  have hx := (coord_bounds (scale_pos hk) (interior_subset ht)).1
  rw [(amplitude_deriv hk t).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hx) (sq_nonneg _))
    (by positivity)

theorem V_le_first (hk : k < n) (hs : 0 ≤ s) (hq : normalizedQ n k s = 0)
    (ht : t ∈ Icc s (scale n k)) : |normalizedV n k t| ≤ |normalizedV n k s| := by
  have h := amplitude_anti hk ⟨hs,ht.1.trans ht.2⟩ ⟨hs.trans ht.1,ht.2⟩ ht.1
  have hw := (hs.trans ht.1).trans (width_bounds (scale_pos hk) ⟨hs.trans ht.1,ht.2⟩).1
  rw [amplitude,amplitude,hq,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [sq_abs,sq_abs]
  exact (le_add_of_nonneg_right (by positivity)).trans h

theorem first_lower (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37) (grid : RootData n k u i) :
    0.2*k ≤ beta n k * u i := by
  have hkn : k < n := by omega
  have hb := scale_pos hkn
  have hβ : 0 < beta n k := div_pos (scale_pos (by omega)) hb
  have ha : 0 < speed n k := by unfold speed; positivity
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu' : (k:ℝ) ≤ 37 := by exact_mod_cast hu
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

#print axioms first_lower

private theorem exp_small {x : ℝ} (hx : x ≤ 0.35) : Real.exp x ≤ 1.5 := by
  have he : Real.exp 0.175 ≤ 1/0.825 := by
    rw [le_div_iff₀ (by norm_num)]
    have h := Real.add_one_le_exp (-0.175)
    rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at h
    linarith
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [show (0.35:ℝ) = 0.175+0.175 by norm_num,Real.exp_add]
  exact (mul_le_mul he he (by positivity) (by positivity)).trans (by norm_num)

theorem product_dilation (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37)
    (grid : RootData n k u i) :
    0 ≤ deleted u i (u i) ∧ Real.exp (0.07*k) * deleted u i (u i) ≤ 1.5 := by
  have hd := derivative_zero (by positivity : 0 ≤ (k:ℝ)) (grid.equation 0)
  have least (j) : u i ≤ u j := by
    rcases eq_or_ne j i with rfl|hne
    · exact le_rfl
    exact (grid.first j hne).le
  obtain ⟨hl,hm,hm'⟩ := first_product (by omega : 3 ≤ n-k) grid.pos hd i least
  refine ⟨hl,?_⟩
  by_cases hs : k ≤ 4
  · have hi : deleted u i (u i) ≤ 1 := by
      apply Finset.prod_le_one₀
      · exact fun j _ => sub_nonneg.mpr ((div_le_one (grid.pos j)).mpr (least j))
      exact fun j _ => sub_le_self _ (div_nonneg (grid.pos i).le (grid.pos j).le)
    exact (mul_le_of_le_one_right (by positivity) hi).trans
      (exp_small (by linarith [show (k:ℝ) ≤ 4 by exact_mod_cast hs]))
  have h0 : 0 < ((n-k:ℕ):ℝ)-2 := by
    rw [Nat.cast_sub (by omega : k ≤ n)]
    linarith [show (256:ℝ) ≤ n by exact_mod_cast hn,show (k:ℝ) ≤ 37 by exact_mod_cast hu]
  have h : deleted u i (u i) ≤ Real.exp (1-beta n k*u i) := by
    have he := Real.add_one_le_exp ((1-beta n k*u i)/(((n-k:ℕ):ℝ)-2))
    refine hm'.trans ((pow_le_pow_left₀ hm (le_trans (le_of_eq ?_) he) _).trans_eq ?_)
    · unfold mass; ring
    rw [←Real.exp_nat_mul,Nat.cast_sub (by omega : 2 ≤ n-k),Nat.cast_ofNat,
      mul_div_cancel₀ _ h0.ne']
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.exp (0.07*k))).trans ?_
  rw [←Real.exp_add]
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  exact exp_small (by linarith [first_lower hn hk hu grid])

theorem amplitude_bound (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (ht : t ∈ Icc (u i) (scale n k)) :
    Real.exp (0.07*k) * |normalizedV n k t| ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  have hb := scale_pos (show k < n by omega)
  have hi := grid.pos i
  have ht' := ht.1.trans ht.2
  obtain ⟨hd,h⟩ := product_dilation hn hk hu grid
  have hV := V_le_first (by omega : k < n) hi.le (by rw [←hq,node_Q_zero grid.pos]) ht
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ Real.exp (0.07*k))).trans ?_
  have he : 0 ≤ 2-u i/scale n k := by linarith [(div_le_one hb).mpr ht']
  rw [V_at_node (by omega) grid.pos hq,abs_mul,abs_mul,abs_neg,abs_of_pos hi,abs_of_nonneg hd,
    nodeWeight,abs_of_nonneg (by positivity)]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hb.le,
    show 0 ≤ Real.exp (0.07*k) * deleted u i (u i) * u i by positivity]

#print axioms amplitude_bound
end KiwiLean.R411.Central
