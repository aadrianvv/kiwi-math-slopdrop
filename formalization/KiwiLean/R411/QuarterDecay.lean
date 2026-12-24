import KiwiLean.R411.QuarterAmplitude
import KiwiLean.R411.QuarterFractional

/-! # Exponential decay of stationary amplitudes through k = n/4 -/
namespace KiwiLean.R411.Quarter
open Set Central Real NearLarge
open Spline (D sigma)
variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {t a b c : ℝ} {F : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
private theorem scale_checks_decay :
    ∀ i : Fin 50, 31 ≤ i.val → (0.2 * 0.915^i.val : ℚ)^2 < smallScale i.val ^ 2 * i.val := by
  decide +kernel

theorem test_decay (hn : 100 ≤ n) (hl : 31 ≤ k) (hm : k ≤ 49) (hu : 4*k ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.2 * Real.exp (-0.09*k) < |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [Spline.chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at he
  refine ⟨f,hf,lt_of_lt_of_le ?_ ((small_fractional_bound hn hu (by omega)).trans he)⟩
  have hex : Real.exp (-0.09) ≤ 0.915 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.09)]
  rw [mul_comm (-0.09:ℝ),Real.exp_nat_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hex k)
    (by norm_num : (0:ℝ) ≤ 0.2)) ?_
  have := smallScale_pos k
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (smallScale k : ℝ),Real.sq_sqrt (by positivity)]
  have he' := scale_checks_decay ⟨k,by omega⟩ hl
  dsimp only at he'
  have h := (Rat.cast_lt (K := ℝ)).mpr he'
  push_cast at h ⊢
  exact h

theorem product_decay (hn : 100 ≤ n) (hk : 31 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) :
    0 ≤ deleted u i (u i) ∧ Real.exp (0.08*k) * deleted u i (u i) ≤ 3 * Real.exp (-0.09*k) := by
  have hd := derivative_zero (by positivity : 0 ≤ (k:ℝ)) (grid.equation 0)
  have least (j) : u i ≤ u j := by
    rcases eq_or_ne j i with rfl|hne
    · exact le_rfl
    exact (grid.first j hne).le
  obtain ⟨hl,hm,hm'⟩ := first_product (by omega : 3 ≤ n-k) grid.pos hd i least
  refine ⟨hl,?_⟩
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
  have hh : 0.08*k+(1-beta n k*u i) ≤ 1+-0.09*k := by
    linarith [first_lower hn (by omega) hu grid]
  rw [←Real.exp_add]
  refine (Real.exp_le_exp.mpr hh).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)

theorem amplitude_decay (hn : 100 ≤ n) (hk : 31 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (ht : t ∈ Icc (u i) (scale n k)) :
    Real.exp (0.08*k) * |normalizedV n k t| ≤ 0.2 * Real.exp (-0.09*k) := by
  have hb := scale_pos (show k < n by omega)
  have hi := grid.pos i
  have ht' := ht.1.trans ht.2
  obtain ⟨hd,h⟩ := product_decay hn hk hu grid
  have hV := V_le_first (by omega : k < n) hi.le (by rw [←hq,node_Q_zero grid.pos]) ht
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ Real.exp (0.08*k))).trans ?_
  have he : 0 ≤ 2-u i/scale n k := by linarith [(div_le_one hb).mpr ht']
  rw [V_at_node (by omega) grid.pos hq,abs_mul,abs_mul,abs_neg,abs_of_pos hi,abs_of_nonneg hd,
    nodeWeight,abs_of_nonneg (by positivity)]
  have hh : 6/(2*(k:ℝ)+1) ≤ 0.2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (31:ℝ) ≤ k by exact_mod_cast hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [show -0.09*(k:ℝ) = -(k*0.09) by ring] at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hb.le,
    show 0 ≤ Real.exp (0.08*k) * deleted u i (u i) * u i by positivity]

theorem central_decay (hn : 100 ≤ n) (hk : 31 ≤ k) (hu : 4*k ≤ n)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (hf : IntervalAdmissible n a b F) (hl : a ≤ c) (hb : c+2 ≤ b)
    (ht : t ∈ Icc (u i) (scale n k)) :
    |sectionJet n k F c t| ≤ 0.2 * Real.exp (-0.09*k) := by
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
  refine le_trans ?_ (amplitude_decay hn hk hu grid hq ⟨hs,hs'.trans ht.2⟩)
  rw [sectionJet,normalizedV,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (abs_nonneg _)

#print axioms test_decay
#print axioms central_decay
end KiwiLean.R411.Quarter
