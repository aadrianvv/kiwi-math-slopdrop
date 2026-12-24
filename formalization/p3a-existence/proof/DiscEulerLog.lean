import EulerComplexConvolution
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem weighted_series_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (f g : ℕ→ℂ) (h0 : f 0=g 0)
    (h : ∀ n, (∑ i, if w i∣n then f (n/w i) else 0) =
      ∑ i, if w i∣n then g (n/w i) else 0) : f=g := by
  classical
  let W := Finset.univ.image w
  have hnW : W.Nonempty := Finset.univ_nonempty.image w
  let k := W.min' hnW
  obtain ⟨i₀,_,hki⟩ := Finset.mem_image.mp (Finset.min'_mem W hnW)
  have hk : 0<k := by change 0<W.min' hnW; rw [← hki]; exact hw i₀
  have hmin (i : ι) : k≤w i := Finset.min'_le W _ (Finset.mem_image_of_mem w (Finset.mem_univ _))
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simpa only [hn] using h0
    have H := h (n*k)
    rw [←sub_eq_zero,←Finset.sum_sub_distrib] at H
    have step (i : ι) : (if w i ∣ n*k then f (n*k/w i) else 0) -
        (if w i ∣ n*k then g (n*k/w i) else 0) = if w i=k then f n-g n else 0 := by
      by_cases hwk : w i=k
      · rw [ite_eq_left hwk,hwk,ite_eq_left (dvd_mul_left k n),Nat.mul_div_cancel n hk]
        rw [ite_eq_left (dvd_mul_left k n)]
      · rw [ite_eq_right hwk]
        split_ifs with hdiv
        · have hh : n*k/w i<n := (Nat.div_lt_iff_lt_mul (hw i)).mpr
            (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hmin i) (Ne.symm hwk)) (Nat.pos_of_ne_zero hn))
          rw [ih _ hh,sub_self]
        · exact sub_zero _
    simp_rw [step] at H
    rw [←Finset.sum_filter,Finset.sum_const] at H
    have hpos : 0<(Finset.univ.filter (fun i => w i=k)).card :=
      Finset.card_pos.mpr ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hki⟩⟩
    rw [nsmul_eq_mul] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by exact_mod_cast hpos.ne'))

/-- The actual analytic logarithm of the normalized quotient has the
exact Euler convolution as its Taylor coefficients. -/
theorem disc_log_has_euler_coefficients {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (R : Polynomial ℤ) (E : Multiset (ℕ×ℤ))
    (hE : ∀ a∈E,0<a.1)
    (h : (E.map eulerBinomial).prod = algebraMap (Polynomial ℤ) (RatFunc ℤ) R /
      algebraMap (Polynomial ℤ) (RatFunc ℤ) (1-Polynomial.X))
    (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE)
    (H : ℂ→ℂ) (hH0 : H 0=1)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0)
    (hprod : ∀ z, ‖z‖<1 → (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z) :
    ∃ L : ℂ→ℂ, L 0=0 ∧
      (∀ z, ‖z‖<1 → AnalyticAt ℂ L z ∧ Complex.exp (L z)=H z ∧ (L z).re=Real.log ‖H z‖) ∧
      DiscSeries L (fun n => -(complexArithmetic e*reciprocalIndex) n) := by
  classical
  obtain ⟨L,hL0,hL⟩ := disc_logarithm H hH0 hH
  obtain ⟨b,hb⟩ := analytic_disc_hasSeries L (fun z hz => (hL z hz).2.1)
  have hW := weighted_disc_packet_log w hw R E hE h H L hL0
    (fun z hz => ⟨(hL z hz).2.1,(hL z hz).2.2.1⟩) hprod
  have hbW := analytic_weighted_log_coefficients w hw L b hb E hE hW
  have h0 : b 0 = 0 := by
    have H := (hb 0 (by simp)).2.tsum_eq
    rw [hL0,tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at H
    simpa using H
  have hbEq := weighted_series_injective w hw b
    (fun n => -(complexArithmetic e*reciprocalIndex) n) (by simpa using h0)
    (fun n => (hbW n).trans ((weighted_log_from_euler w hw E hE e he n).symm))
  refine ⟨L,hL0,fun z hz => (hL z hz).2,?_⟩
  rwa [←hbEq]

#print axioms disc_log_has_euler_coefficients
end KiwiLean.P3a
