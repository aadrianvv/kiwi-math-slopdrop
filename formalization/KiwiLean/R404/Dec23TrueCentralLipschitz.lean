import KiwiLean.R404.Dec23AllSizeCentralBounds
import KiwiLean.R404.Dec23TwoTiltProbability
/-! Genuine, uniformly Lipschitz relative stability of the unregularized
probability of an exact cluster size, from the critical Euclidean one-arm
law. In particular no remainder independent of p and no anomalous
exceptional sizes occur. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem central_relative_lipschitz_from_actual_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop, ∀p:Icc (0:ℝ) 1,
      sizeObservationScale n*|2*(p:ℝ)-1|≤1 →
      |fullVolumeMass p n/fullVolumeMass critical n-1| ≤
        K*(sizeObservationScale n*|2*(p:ℝ)-1|) := by
  obtain ⟨C,_Cp,basic⟩:=central_relative_uniform_budget hc lim 0
  let K:=2*(Real.exp C+2)*Real.exp 40
  have hugeLog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K,by dsimp only [K];positivity,?_⟩
  filter_upwards [basic,hugeLog.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4:ℕ)] with n bd log1 n4
  let s:=sizeObservationScale n
  let t:ℝ:=1/s
  have n0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n4':(4:ℝ)≤n:=by exact_mod_cast n4
  have s0:0≤s:=Real.sqrt_nonneg _
  have s2:s^2=(n:ℝ)*Real.log (n:ℝ):=Real.sq_sqrt (mul_nonneg n0.le (by linarith))
  have nle:(n:ℝ)≤s^2:=by rw [s2];exact le_mul_of_one_le_right n0.le log1
  have two:2≤s:=by nlinarith only [nle,n4',s0]
  have sp:0<s:=by linarith
  have tp:0<t:=one_div_pos.mpr sp
  have th:t≤1/2:=(div_le_iff₀ sp).2 (by linarith)
  have unit:s*t=1:=by dsimp only [t];field_simp
  have cost:(n:ℝ)*t^2≤1:=by
    calc _=(n:ℝ)/s^2:=by dsimp only [t];ring
         _≤1:=(div_le_one (sq_pos_of_pos sp)).2 nle
  have nt:40*(n:ℝ)*t^2≤40:=by linarith only [cost]
  have cp:=positive_exact_mass critical (by norm_num [critical]) (by norm_num [critical]) (by omega : 0<n)
  have cap (v:ℝ)(hv:|v|≤1)(ve:|v|=t):
      fullVolumeMass (animalProbability v hv) n ≤ (Real.exp C+2)*fullVolumeMass critical n:=by
    have bias:2*(animalProbability v hv:ℝ)-1=v:=by change 2*((1+v)/2)-1=v;ring
    have same: sizeObservationScale n*|2*(animalProbability v hv:ℝ)-1|=1:=by rw [bias,ve];exact unit
    have e:=bd (animalProbability v hv) same.le
    rw [same,mul_one] at e
    norm_num only [Nat.cast_zero,zero_add] at e
    have decay:(n:ℝ)^(-(1:ℝ))≤1:=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    apply (div_le_iff₀ cp).1
    linarith only [e,le_abs_self (fullVolumeMass (animalProbability v hv) n/fullVolumeMass critical n-1),decay]
  intro p window
  let u:=2*(p:ℝ)-1
  have ut:|u|≤t:=(le_div_iff₀ sp).2 (by change |u| *s≤1;rw [mul_comm];exact window)
  have wu:|u|≤1:=ut.trans (by linarith)
  have wt:|t|≤1:=by rw [abs_of_pos tp];linarith
  have wm:|-t|≤1:=by rwa [abs_neg]
  have ep:animalProbability u wu=p:=by
    apply Subtype.ext
    change (1+(2*(p:ℝ)-1))/2=(p:ℝ)
    ring
  have e:=central_weighted_lipschitz (by omega : 0<n) tp th ut
  change |fullVolumeMass (animalProbability u wu) n-fullVolumeMass critical n| ≤
    ((|u|/t)*Real.exp (40*(n:ℝ)*t^2))*(fullVolumeMass (animalProbability t wt) n+
      fullVolumeMass (animalProbability (-t) wm) n) at e
  have eq:|u|/t=s*|u|:=by dsimp only [t];simp [div_eq_mul_inv,mul_comm]
  rw [ep,eq] at e
  have pair:fullVolumeMass (animalProbability t wt) n+fullVolumeMass (animalProbability (-t) wm) n ≤
      (2*(Real.exp C+2))*fullVolumeMass critical n:=by
    have a:=cap t wt (abs_of_pos tp)
    have b:=cap (-t) wm (by rw [abs_neg,abs_of_pos tp])
    linarith only [a,b]
  rw [div_sub_one cp.ne',abs_div,abs_of_pos cp,div_le_iff₀ cp]
  refine e.trans ?_
  calc _≤((s*|u|)*Real.exp 40)*((2*(Real.exp C+2))*fullVolumeMass critical n):=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr nt) (mul_nonneg sp.le (abs_nonneg _)))
            pair (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)
       _= _:=by dsimp only [s,u,K];ring

#print axioms central_relative_lipschitz_from_actual_disk
end KiwiLean.R404.Triangular