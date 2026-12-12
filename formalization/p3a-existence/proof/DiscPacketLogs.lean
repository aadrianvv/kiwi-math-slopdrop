import DiscLogIdentities
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def packetLog (E : Multiset (ℕ×ℤ)) (z : ℂ) : ℂ :=
  (E.map (fun a => (a.2:ℂ)*Complex.log (1-z^a.1))).sum

theorem packetLog_zero (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) :
    packetLog E 0=0 := by
  induction E using Multiset.induction_on with
  | empty => rfl
  | cons a E ih =>
    rw [packetLog,Multiset.map_cons,Multiset.sum_cons]
    change (a.2:ℂ)*Complex.log (1-(0:ℂ)^a.1)+packetLog E 0=0
    rw [ih (fun b hb => hE b (Multiset.mem_cons_of_mem hb)),
      zero_pow (hE a (Multiset.mem_cons_self _ _)).ne',sub_zero,Complex.log_one,mul_zero,add_zero]

theorem packetLog_analytic (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (z : ℂ) (hz : ‖z‖<1) :
    AnalyticAt ℂ (packetLog E) z := by
  induction E using Multiset.induction_on with
  | empty => exact analyticAt_const
  | cons a E ih =>
    rw [show packetLog (a ::ₘ E) = (fun u => (a.2:ℂ)*Complex.log (1-u^a.1)+packetLog E u) by
      funext u; simp only [packetLog,Multiset.map_cons,Multiset.sum_cons]]
    exact (analyticAt_const.mul (log_one_sub_pow_analyticAt hz (hE a (Multiset.mem_cons_self _ _)))).add
      (ih (fun b hb => hE b (Multiset.mem_cons_of_mem hb)))

theorem packetLog_exp (R : ℤ[X]) (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (h : (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
      algebraMap ℤ[X] (RatFunc ℤ) (1-X)) (z : ℂ) (hz : ‖z‖<1) :
    Complex.exp (packetLog E z) = R.eval₂ (algebraMap ℤ ℂ) z/(1-z) := by
  let f := Polynomial.eval₂RingHom (algebraMap ℤ ℂ) z
  have hn : ∀ a∈E, 1-z^a.1 ≠ 0 := fun a ha => one_sub_pow_ne_zero hz (hE a ha)
  have he (a : ℕ×ℤ) (neg : Bool) : f (packetPolynomial a neg) =
      (1-z^a.1)^((if neg then -a.2 else a.2).toNat) := by
    rw [packetPolynomial,map_pow,map_sub,map_one,map_pow]
    rw [show f (X : ℤ[X]) = z by simp [f]]
  have hbin (a : ℕ×ℤ) (ha : a∈E) :
      Complex.exp ((a.2:ℂ)*Complex.log (1-z^a.1)) =
        f (packetPolynomial a false) / f (packetPolynomial a true) := by
    rw [Complex.exp_int_mul,Complex.exp_log (hn a ha),he,he]
    change (1-z^a.1)^a.2 = (1-z^a.1)^a.2.toNat / (1-z^a.1)^(-a.2).toNat
    rw [← zpow_natCast_sub_natCast₀ (hn a ha),show (a.2.toNat:ℤ)-((-a.2).toNat:ℤ)=a.2 by omega]
  have hp (T : Multiset (ℕ×ℤ)) :
      (∀ a∈T,a∈E) → Complex.exp (packetLog T z) =
        f (T.map (packetPolynomial · false)).prod / f (T.map (packetPolynomial · true)).prod := by
    induction T using Multiset.induction_on with
    | empty => intro; simp [packetLog]
    | cons a T ih =>
      intro hT
      rw [packetLog, Multiset.map_cons, Multiset.sum_cons, Complex.exp_add,hbin a (hT a (Multiset.mem_cons_self _ _))]
      rw [show (T.map (fun a => (a.2:ℂ)*Complex.log (1-z^a.1))).sum=packetLog T z from rfl,
        ih (fun b hb => hT b (Multiset.mem_cons_of_mem hb)),div_mul_div_comm]
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul]
  have hden : f (E.map (packetPolynomial · true)).prod ≠ 0 := by
    rw [map_multiset_prod,Multiset.map_map]
    apply Multiset.prod_ne_zero
    intro hh
    obtain ⟨a,ha,ha0⟩ := Multiset.mem_map.mp hh
    rw [Function.comp_apply,he] at ha0
    exact pow_ne_zero _ (hn a ha) ha0
  have hz1 : 1-z≠0 := by simpa only [pow_one] using one_sub_pow_ne_zero hz Nat.one_pos
  rw [hp E (fun _ h => h),div_eq_div_iff hden hz1]
  have H := congrArg f (finiteEuler_cross_product R E hE h)
  simp only [map_mul,map_sub,map_one] at H
  have h1 : f (X : ℤ[X]) = z := by simp [f]
  rw [h1] at H
  change f (E.map (packetPolynomial · false)).prod * (1-z) = f R * f (E.map (packetPolynomial · true)).prod
  rw [H,mul_comm (1-z)]

/-- The weighted analytic logarithm is the finite normalized packet log. -/
theorem weighted_disc_packet_log {ι : Type*} [Fintype ι] (w : ι→ℕ)
    (hw : ∀ i,0<w i) (R : ℤ[X]) (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (h : (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
      algebraMap ℤ[X] (RatFunc ℤ) (1-X))
    (H L : ℂ→ℂ) (hL0 : L 0=0)
    (hL : ∀ z, ‖z‖<1 → AnalyticAt ℂ L z ∧ Complex.exp (L z)=H z)
    (hprod : ∀ z, ‖z‖<1 → (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z) :
    ∀ z, ‖z‖<1 → (∑ i,L (z^w i)) = packetLog E z := by
  let F (z : ℂ) := ∑ i,L (z^w i)
  have f0 : F 0=packetLog E 0 := by
    rw [packetLog_zero E hE]
    exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (hw i).ne',hL0]
  have hpow (z : ℂ) (hz : ‖z‖<1) (i : ι) : ‖z^w i‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (hw i).ne'
  apply normalized_logs_eq F (packetLog E) f0
  · intro z hz
    have hz' : ‖z‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    have H : AnalyticAt ℂ F z := by
      apply Finset.analyticAt_fun_sum
      intro i _
      have hP : AnalyticAt ℂ (fun y : ℂ => y^w i) z := analyticAt_id.pow _
      exact AnalyticAt.comp (g:=L) (f:=fun y : ℂ => y^w i) (hL _ (hpow z hz' i)).1 hP
    exact H.differentiableAt.differentiableWithinAt
  · intro z hz
    exact (packetLog_analytic E hE z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    change Complex.exp (∑ i,L (z^w i)) = Complex.exp (packetLog E z)
    rw [Complex.exp_sum,packetLog_exp R E hE h z hz]
    simp_rw [fun i => (hL _ (hpow z hz i)).2]
    have hn : 1-z≠0 := by simpa only [pow_one] using one_sub_pow_ne_zero hz Nat.one_pos
    exact (eq_div_iff hn).mpr (by rw [mul_comm];exact hprod z hz)

#print axioms weighted_disc_packet_log
end KiwiLean.P3a
