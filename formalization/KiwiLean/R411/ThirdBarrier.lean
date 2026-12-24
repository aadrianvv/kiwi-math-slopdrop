import KiwiLean.R411.CollarTerms

/-! # A wider endpoint comparison for k = n−3

The last two thirds of the Chebyshev grid clear the whole width 0.46.
A barrier started at −1 therefore controls the interval through 0.44.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Real Set Finset Polynomial
open Spline (D)

variable {n k m : ℕ} {d : ℝ} {z : ℕ → ℝ}

def thirdWidth (d : ℝ) := d/0.44 * 0.46

theorem third_bounds (hd : d ∈ Ioc (0:ℝ) 0.44) :
    d < thirdWidth d ∧ thirdWidth d ≤ 0.46 := by
  unfold thirdWidth
  rw [show d/0.44 * 0.46 = d*23/22 by ring]
  constructor <;> linarith [hd.1,hd.2]

theorem third_barrier_of_hundred (hn : 100 ≤ n) (hk : k+3 = n) :
    1.22 * barrier n 1 0.46 < k := by
  let l := (n+2)/3
  have hl : l ≤ n := by unfold l; omega
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  let f := fun i : ℕ => 1/(1+min 0.46 (grid ((i:ℝ)/n)))
  have h1 : ∑ i ∈ range l, f i ≤ l := by
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
    intro i _
    have hh := le_min (by norm_num : (0:ℝ) ≤ 0.46) (grid_nonneg ((i:ℝ)/n))
    exact (div_le_one (by linarith : 0 < 1+min 0.46 (grid ((i:ℝ)/n)))).mpr (by linarith)
  have h2 : ∑ i ∈ range (n-l), f (l+i) ≤ ((n:ℝ)-l)*0.685 := by
    refine le_trans (sum_le_sum (g := fun _ => (0.685:ℝ)) ?_) (by simp [Nat.cast_sub hl])
    intro i hi
    have hu := mem_range.mp hi
    have hu' : ((l+i:ℕ):ℝ) ≤ n := by exact_mod_cast (show l+i ≤ n by omega)
    have hl' : (n:ℝ) ≤ 3*(l+i:ℕ) := by
      exact_mod_cast (show n ≤ 3*(l+i) by unfold l; omega)
    have hc : Real.cos (π*((l+i:ℕ)/n:ℝ)) ≤ 1/2 := by
      rw [←Real.cos_pi_div_three]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by positivity,by linarith [Real.pi_pos]⟩
      · exact ⟨by positivity,mul_le_of_le_one_right Real.pi_pos.le
          ((div_le_one (by positivity)).mpr hu')⟩
      field_simp
      linarith
    have he : 0.46 ≤ grid ((l+i:ℕ)/n:ℝ) := by unfold grid; linarith
    unfold f
    rw [min_eq_left he]
    norm_num
  have he : barrier n 1 0.46 = ∑ i ∈ range (l+(n-l)), f i := by
    rw [Nat.add_sub_of_le hl]; rfl
  have hl' : 3*(l:ℝ) ≤ n+2 := by exact_mod_cast (show 3*l ≤ n+2 by unfold l; omega)
  have hk' : (k:ℝ)+3 = n := by exact_mod_cast hk
  rw [he,sum_range_add]
  linarith only [h1,h2,hn',hl',hk']

theorem third_term_of_hundred (hn : 100 ≤ n) (hk : k+3 = n) (hd : d ∈ Ioc (0:ℝ) 0.44)
    (hc : Capped n (thirdWidth d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  let a := d/0.44
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hd.1 (by norm_num),(div_le_one (by norm_num)).mpr hd.2⟩
  have hb := hd.1.trans (third_bounds hd).1
  have he := hc.phi_le (b := 0.46) (u := 1) ha (by norm_num) (by norm_num)
  have hp := mul_pos ha.1 (by norm_num : (0:ℝ) < 1)
  apply derivative_comparison (x := -(a*1)) (term_splits _ _)
    (fun i => (neg_neg_of_pos hp).trans_le (hc.nonneg hb.le i))
    hd.1.le (by linarith [hd.1]) (by omega)
  rw [show d/2 - -(a*1) = 1.22*a by unfold a; ring,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans_lt (third_barrier_of_hundred hn hk)

theorem third_gain_of_hundred (hn : 100 ≤ n) (hk : k+3 = n) (hd : d ∈ Ioc (0:ℝ) 0.44) :
    Gain n k (thirdWidth d) d := by
  have hn0 : 0 < n := by omega
  have hk' : (97:ℝ) ≤ k := by exact_mod_cast (show 97 ≤ k by omega)
  have hk'' : (k:ℝ)+3 = n := by exact_mod_cast hk
  have hl := hd.1
  have hb := hl.trans (third_bounds hd).1
  have hu : thirdWidth d ≤ 1.01 * width n k :=
    (third_bounds hd).2.trans (by unfold width; field_simp; linarith)
  have hD : 0 < D n k := by unfold D; positivity
  have hlt : (1.01*0.952:ℝ)^k < 1/4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 40 ≤ k by omega)).trans_lt
      (by norm_num)
  have hh : thirdWidth d ^ k * ((n-k).factorial:ℝ) * D n k / n.factorial < 1/4 := by
    apply lt_of_le_of_lt _ hlt
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_bound hn0 (by omega : 0 < k))
      (by positivity : (0:ℝ) ≤ 1.01^k))
    rw [←mul_div_assoc,←mul_assoc,←mul_assoc,←mul_pow]
    gcongr
  have he : (1-d/thirdWidth d)^(n-k) ≤ 1/2 := by
    rw [show n-k=3 by omega,show d/thirdWidth d = 0.44/0.46 by unfold thirdWidth; field_simp]
    norm_num
  unfold Gain
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  linarith only [hh,he]

theorem third_barrier (hn : 256 ≤ n) (hk : k+3 = n) :
    1.22 * barrier n 1 0.46 < k :=
  third_barrier_of_hundred (by omega) hk

theorem third_term (hn : 256 ≤ n) (hk : k+3 = n) (hd : d ∈ Ioc (0:ℝ) 0.44)
    (hc : Capped n (thirdWidth d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| :=
  third_term_of_hundred (by omega) hk hd hc

theorem third_gain (hn : 256 ≤ n) (hk : k+3 = n) (hd : d ∈ Ioc (0:ℝ) 0.44) :
    Gain n k (thirdWidth d) d :=
  third_gain_of_hundred (by omega) hk hd

#print axioms third_term_of_hundred
#print axioms third_gain_of_hundred
end KiwiLean.R411.Collar
