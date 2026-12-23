import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A scalar mass-band test suffices to normalize a bounded cumulative
power tail. The terminal term on the ray n, 2n, 4n,… is controlled uniformly
rather than exchanging an a priori unbounded series and a limit. -/
noncomputable section
namespace KiwiLean.R404
open Filter Real
open scoped Topology

theorem dyadic_contraction_limit (v:ℕ→ℝ) {a l B:ℝ} (a0:0≤a) (a1:a<1)
    (bound:∀ᶠ n in atTop,|v n|≤B)
    (band:Tendsto (fun n=>v n-a*v (2*n)) atTop (𝓝 ((1-a)*l))):
    Tendsto v atTop (𝓝 l):=by
  have den:0<1-a:=sub_pos.mpr a1
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let e:=ε/2
  have ep':0<e:=half_pos ep
  obtain ⟨N,H⟩:=eventually_atTop.mp (bound.and (Metric.tendsto_nhds.mp band (e*(1-a)) (mul_pos ep' den)))
  have shift (n:ℕ) (hn:N≤n):|v n-l|≤ e*(1-a)+a*|v (2*n)-l|:=by
    obtain ⟨_,h⟩:=H n hn
    rw [Real.dist_eq] at h
    calc |v n-l|=|(v n-a*v (2*n)-(1-a)*l)+a*(v (2*n)-l)|:=by congr 1;ring
         _ ≤ |v n-a*v (2*n)-(1-a)*l|+|a*(v (2*n)-l)|:=abs_add_le .. 
         _ ≤ _:=by rw [abs_mul,abs_of_nonneg a0];exact add_le_add_right h.le _
  have it (k:ℕ):∀n, N≤n→|v n-l|≤ e+a^k*(B+|l|):=by
    induction k with
    | zero =>
      intro n hn
      simp only [pow_zero,one_mul]
      exact (abs_sub _ _).trans ((add_le_add_right (H n hn).1 _).trans (le_add_of_nonneg_left ep'.le))
    | succ k ih =>
      intro n hn
      calc _ ≤ _:=shift n hn
           _ ≤ e*(1-a)+a*(e+a^k*(B+|l|)):=add_le_add_right (mul_le_mul_of_nonneg_left (ih _ (by omega)) a0) _
           _ = _:=by rw [pow_succ];ring
  have vanish:Tendsto (fun k:ℕ=>e+a^k*(B+|l|)) atTop (𝓝 e):=by
    simpa only [zero_mul,add_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one a0 a1).mul_const (B+|l|)).const_add e
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  exact (le_of_tendsto_of_tendsto' tendsto_const_nhds vanish (fun k=>it k n hn)).trans_lt (half_lt_self ep)

theorem power_tail_limit_iff_dyadic_band (T:ℕ→ℝ) {ζ l B:ℝ} (zp:0<ζ)
    (bound:∀ᶠ n:ℕ in atTop,|(n:ℝ)^ζ*T n|≤B):
    Tendsto (fun n:ℕ=>(n:ℝ)^ζ*T n) atTop (𝓝 l) ↔
    Tendsto (fun n:ℕ=>(n:ℝ)^ζ*(T n-T (2*n))) atTop (𝓝 ((1-(2:ℝ)^(-ζ))*l)):=by
  let a:=(2:ℝ)^(-ζ)
  let v:=fun n:ℕ=>(n:ℝ)^ζ*T n
  have a0:0≤a:=Real.rpow_nonneg (by norm_num) _
  have a1:a<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr zp)
  have ep (n:ℕ):a*v (2*n)=(n:ℝ)^ζ*T (2*n):=by
    dsimp only [a,v]
    rw [Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num:(0:ℝ)≤2) (Nat.cast_nonneg _),Real.rpow_neg (by norm_num:(0:ℝ)≤2)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num:(0:ℝ)<2) ζ).ne']
  have eq:(fun n=>v n-a*v (2*n))=(fun n:ℕ=>(n:ℝ)^ζ*(T n-T (2*n))):=by
    funext n
    rw [ep,mul_sub]
  constructor
  · intro h
    have grow:Tendsto (fun n:ℕ=>2*n) atTop atTop:=tendsto_atTop_mono (fun n=>(by omega:n≤2*n)) tendsto_id
    have H:Tendsto (fun n=>v n-a*v (2*n)) atTop (𝓝 (l-a*l)):=h.sub ((h.comp grow).const_mul a)
    simpa only [eq,sub_mul,one_mul] using H
  · intro h
    apply dyadic_contraction_limit v a0 a1 bound
    rw [eq]
    exact h

#print axioms dyadic_contraction_limit
#print axioms power_tail_limit_iff_dyadic_band
end KiwiLean.R404
end
