import KiwiLean.R411.HighCosts
import KiwiLean.R411.ThirdNear

/-! R411. A uniform high-order collar for all degrees from 17 through
99. The barrier certificate is evaluated once per degree. A monotone
factorial bound handles all relevant derivative orders together. -/
namespace KiwiLean.R411.HighTable
open Set Polynomial Collar Finset
open Spline (D sigma D_step)
set_option autoImplicit false

variable {n k m : ℕ} {d L : ℝ} {F : ℝ → ℝ} {z : ℕ → ℝ}

theorem single_cost (hn : 0 < n) (i : ℕ) (hi : i < n) :
    1/(0.12 + min 0.34 (Collar.grid ((i:ℝ)/n))) ≤ (cost n i:ℝ)/1000 := by
  have hd : (0:ℝ) < 0.12 + min 0.34 (4.4*((i:ℝ)/n)^2) := by positivity
  have hi' : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩
  refine (one_div_le_one_div_of_le hd (add_le_add le_rfl
    (Collar.grid_lower hi' (by norm_num)))).trans ?_
  have h : 1000000*n^2 ≤ cost n i * (120*n^2 + min (340*n^2) (4400*i^2)) := by
    unfold cost
    rw [mul_comm (_+1)]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0 < 120*n^2 + min (340*n^2) (4400*i^2))).le
  have hr : 1000000*(n:ℝ)^2 ≤ cost n i * (120*(n:ℝ)^2 + min (340*(n:ℝ)^2) (4400*(i:ℝ)^2)) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ hd (by norm_num)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n^2 by positivity)
  rw [mul_assoc (cost n i:ℝ),add_mul,min_mul_of_nonneg _ _ (by positivity),div_pow,
    mul_assoc (4.4:ℝ),div_mul_cancel₀ _ (by positivity)]
  rw [show (0.34:ℝ)*n^2 = (340*(n:ℝ)^2)/1000 by ring,
    show (4.4:ℝ)*i^2 = 4400*(i:ℝ)^2/1000 by ring,min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  linarith only [hr]

theorem barrier_bound (hn : 17 ≤ n) (hu : n < 100) (hk : 7*n ≤ 10*k) :
    (0.12+0.18/2)*Collar.barrier n 0.12 0.34 < (k:ℝ) := by
  have h (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range m, 1/(0.12 + min 0.34 (Collar.grid ((i:ℝ)/n))) ≤
        (total n m:ℝ)/1000 := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [sum_range_succ,total,Nat.cast_add,add_div]
      exact add_le_add (ih (by omega)) (single_cost (by omega) _ hm)
  have hc := costs ⟨n-17,by omega⟩
  dsimp only at hc
  rw [Nat.add_sub_of_le hn] at hc
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h n le_rfl) (by positivity)) ?_
  have h1 : 21*(total n n:ℝ) < 70000*n := by exact_mod_cast hc
  have h2 : 7*(n:ℝ) ≤ 10*k := by exact_mod_cast hk
  linarith only [h1,h2]

theorem controls (hn : 17 ≤ n) (hu : n < 100) (hk : 7*n ≤ 10*k) (hr : k+4 ≤ n)
    (hd : d ∈ Ioc 0 (0.18:ℝ)) (hc : Capped n (d/0.18*0.34) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  let a := d/0.18
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hd.1 (by norm_num),(div_le_one (by norm_num : (0:ℝ) < 0.18)).mpr hd.2⟩
  have he := hc.phi_le (u := 0.12) ha (by norm_num) (by norm_num)
  apply derivative_comparison (x := -(a*0.12)) (term_splits _ _)
    (fun i => (neg_neg_of_pos (mul_pos ha.1 (by norm_num : (0:ℝ) < 0.12))).trans_le
      (hc.nonneg (mul_pos ha.1 (by norm_num)).le i)) hd.1.le (by linarith [hd.1,ha.1]) (by omega)
  rw [show d/2 - -(a*0.12) = (0.12+0.18/2)*a by unfold a; ring,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt (barrier_bound hn hu hk)

theorem jet_bound (hn : 0 < n) (hk : k ≤ n) :
    ((n-k).factorial : ℝ) * D n k ≤ sigma n := by
  induction hk using Nat.decreasingInduction with
  | self => simp [D_self_sigma hn]
  | of_succ j hj ih =>
    have dj : 0 ≤ D n j := by unfold D; positivity
    have d : ((n:ℝ)-j)*D n j ≤ D n (j+1) := by
      have h : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      apply le_of_mul_le_mul_left _ (show 0 < 2*(j:ℝ)+1 by positivity)
      rw [D_step hj,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) dj
    have he : ((n-j).factorial : ℝ) = ((n:ℝ)-j) * (n-(j+1)).factorial := by
      conv => lhs; rw [show n-j = n-(j+1)+1 by omega, Nat.factorial_succ]
      rw [Nat.cast_mul, show n-(j+1)+1=n-j by omega, Nat.cast_sub (by omega)]
    rw [he,mul_comm ((n:ℝ)-j),mul_assoc]
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans ih

theorem power_bound (hn : 17 ≤ n) (hk : 7*n ≤ 10*k) :
    (0.34:ℝ)^k * 2^n < 1/2 := by
  apply lt_of_pow_lt_pow_left₀ 10 (by norm_num)
  rw [mul_pow,←pow_mul,mul_comm k,←pow_mul (2:ℝ),mul_comm n 10,pow_mul (2:ℝ) 10 n]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.34) (by norm_num) hk) (by positivity)) ?_
  rw [pow_mul,←mul_pow]
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt (by norm_num)

theorem gain (hn : 17 ≤ n) (hk : 7*n ≤ 10*k) (hr : k+4 ≤ n) (hd : d ∈ Ioc 0 (0.18:ℝ)) :
    Gain n k (d/0.18*0.34) d := by
  let b := d/0.18*0.34
  have h := hd.1
  have hp : 0 < b := by unfold b; positivity
  have hw : b ≤ 0.34 := mul_le_of_le_one_left (by norm_num) ((div_le_one (by norm_num : (0:ℝ) < 0.18)).mpr hd.2)
  have he : d/b = 0.18/0.34 := by unfold b; field_simp
  have h1 : 2*b^k*((n-k).factorial:ℝ)*D n k/n.factorial ≤ (0.34:ℝ)^k * 2^n := by
    rw [mul_assoc (2*b^k)]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (jet_bound (by omega : 0 < n) (by omega : k ≤ n)) (by positivity)) (by positivity)) ?_
    have eq : 2*b^k*sigma n/(n.factorial:ℝ) = b^k*2^n := by
      rw [sigma,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
      field_simp
    rw [eq]
    gcongr
  have h2 : (1-d/b)^(n-k) ≤ 1/2 := by
    rw [he]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n-k)).trans
      (by norm_num)
  change 2*b^k*((n-k).factorial:ℝ)*D n k/n.factorial < 1 - (1-d/b)^(n-k)
  exact (h1.trans_lt (power_bound hn hk)).trans_le (by linarith only [h2])

theorem near (hn : 17 ≤ n) (hu : n < 100) (hk : 7*n ≤ 10*k) (hr : k+4 ≤ n)
    (hd : d ∈ Set.Ioc 0 (0.18:ℝ)) (hL : 2 ≤ L) (hf : IntervalAdmissible n 0 L F) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧
      |iteratedDeriv k F d| < |iteratedDeriv k G 0| := by
  let b := d/0.18*0.34
  have h := hd.1
  have hw : b ≤ 0.34 := mul_le_of_le_one_left (by norm_num) ((div_le_one (by norm_num : (0:ℝ) < 0.18)).mpr hd.2)
  have hd' : d ≤ b := by unfold b; rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 0.18)]; linarith
  have hm : b ∈ Ioc (0:ℝ) (7/15) := ⟨h.trans_le hd',by linarith⟩
  have hrad : (n:ℝ)*(2*b)^(n-1) < 1 := by
    have := hm.1
    have u : (n:ℝ) ≤ 100 := by exact_mod_cast hu.le
    refine lt_of_le_of_lt (mul_le_mul u
      ((pow_le_pow_left₀ (by positivity : 0 ≤ 2*b) (by linarith : 2*b ≤ 0.68) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 16 ≤ n-1)))
      (by positivity) (by norm_num)) (by norm_num)
  have hh := (alternant_of_radius (by omega) hrad hL hm).pairs (by omega) hL hm
  have ht : ControlsTerms n k b d := fun hc => controls hn hu hk hr hd hc
  have he := hh.dominance_of_terms (by omega) ⟨h,hd'⟩ ht
  exact Collar.compare (by omega) hL ⟨hm.1,by linarith [hm.2]⟩ ⟨h.le,hd'⟩
    (gain hn hk hr hd) he hf

#print axioms near
end KiwiLean.R411.HighTable
