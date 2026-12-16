import KiwiLean.R552.MesoscopicActivity
import KiwiLean.R552.MesoscopicTriangles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing mesoscopic local energy along bounded-discrepancy sequences

Once D(qd) is bounded on a fixed-q sequence, the log-scale MVT chooses
a common mesoscopic regime, and the explicit high-degree cutoff cost
vanishes. This supplies the quantitative probabilistic input to §2.
-/

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology Classical
noncomputable section
namespace KiwiLean.R552

theorem tendsto_pow_floor_geometric (k : ℕ) {c : ℝ} (hc : 0 < c) (hc₁ : c < 1) :
    Tendsto (fun τ : ℝ => τ^k*c^⌊τ⌋₊) atTop (𝓝 0) := by
  have hlog := Real.log_neg hc hc₁
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (-Real.log c)
    (neg_pos.mpr hlog)).const_mul c⁻¹
  have hT' : Tendsto (fun τ : ℝ => c⁻¹*(τ^k*Real.exp (τ*Real.log c))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_neg,mul_zero,mul_comm (Real.log c)] using hT
  refine squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun τ hτ => by positivity) ?_ hT'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with τ hτ
  have hF : τ-1 ≤ (⌊τ⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one τ]
  have hF' := mul_le_mul_of_nonpos_right hF hlog.le
  have hExp : c^⌊τ⌋₊ ≤ c⁻¹ * Real.exp (τ*Real.log c) := calc
    _ = Real.exp ((⌊τ⌋₊:ℝ)*Real.log c) := by rw [Real.exp_nat_mul,Real.exp_log hc]
    _ ≤ Real.exp ((τ-1)*Real.log c) := Real.exp_le_exp.mpr hF'
    _ = _ := by rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log hc,div_eq_mul_inv]; ring
  calc
    _ ≤ τ^k*(c⁻¹*Real.exp (τ*Real.log c)) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mesoscopic_energy_le {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hreg : G.IsRegularOfDegree d)
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 1 ≤ τ) (hτU : τ/d ≤ 1/4) (hm : x*τ^2 = d) (hτd : (d:ℝ) ≤ τ^2) :
    gibbsMean G x (degreeTriangleObservable G)/τ^3 ≤
      7200*(x*deriv (logDiscrepancy G q d) x) +
        8*(q:ℝ)^2*(τ^10*(3/7:ℝ)^⌊τ⌋₊) := by
  let k := ⌊τ⌋₊
  let E := gibbsMean G x (degreeTriangleObservable G)
  let δ := x*deriv (logDiscrepancy G q d) x
  let err := 2*(Fintype.card V:ℝ)^2*(d:ℝ)^3*(3/7:ℝ)^k
  let B := 8*(q:ℝ)^2*(τ^10*(3/7:ℝ)^k)
  have hτ0 : 0 < τ := by linarith only [hτ]
  have hk : (k:ℝ) ≤ τ := Nat.floor_le hτ0.le
  have hDer₀ : (1/(7200*τ^3))*(E-err) ≤ δ := by
    dsimp only [E,err,δ]
    cases d with
    | zero => omega
    | succ D =>
      have h := mesoscopic_derivative_with_error G hq hn hreg hx hxU hτ0
        (by simpa only [Nat.cast_succ] using hτU)
        (by simpa only [Nat.cast_succ] using hm) k hk
      simpa only [Nat.cast_succ] using h
  have hDer : E-err ≤ δ*(7200*τ^3) := by
    rw [one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hDer₀
    exact hDer₀
  have H (k' : ℕ) : (d:ℝ)^k' ≤ (τ^2)^k' :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hτd _
  have HD : err ≤ B := calc
    _ = 8*(q:ℝ)^2*((d:ℝ)^5*(3/7:ℝ)^k) := by dsimp [err]; rw [hn]; push_cast; ring
    _ ≤ 8*(q:ℝ)^2*((τ^2)^5*(3/7:ℝ)^k) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (H 5) (by positivity)) (by positivity)
    _ = _ := by dsimp [B]; ring
  have hBP : B ≤ B*τ^3 := by
    have hh : (1:ℝ) ≤ τ^3 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hτ 3
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (show 0 ≤ B by dsimp [B]; positivity)
  change E/τ^3 ≤ 7200*δ+B
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ δ*(7200*τ^3)+err := by linarith only [hDer]
    _ ≤ δ*(7200*τ^3)+B*τ^3 := add_le_add_right (HD.trans hBP) _
    _ = _ := by ring

theorem gibbsMean_degreeTriangle_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gibbsMean G x (degreeTriangleObservable G) :=
  gibbsMean_nonneg G hx fun M => degreeTriangleObservable_nonneg G M.1

variable {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (H : ∀ n : ℕ, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]

theorem exists_vanishing_mesoscopic_energy {q : ℕ} (hq : 0 < q) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ n, Fintype.card (W n) = 2*q*d n)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      logDiscrepancy (H n) q (d n) ((q:ℝ)*(d n:ℝ)) ≤ C) :
    ∃ τ x : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < τ n ∧ τ n/(d n:ℝ) ≤ 1/4 ∧
        0 < x n ∧ x n ≤ 1/24 ∧ x n*(τ n)^2 = (d n:ℝ)) ∧
      Tendsto (fun n => gibbsMean (H n) (x n) (degreeTriangleObservable (H n))/(τ n)^3) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hbound
  let δ (n : ℕ) (x : ℝ) := x*deriv (logDiscrepancy (H n) q (d n)) x
  let P (n : ℕ) (τ x : ℝ) : Prop :=
    0 < τ ∧ τ/(d n:ℝ) ≤ 1/4 ∧ 0 < x ∧ x ≤ 1/24 ∧ x*τ^2 = (d n:ℝ) ∧
    (d n:ℝ) ≤ τ^2 ∧ 0 ≤ δ n x ∧ δ n x ≤ 4*C/Real.log (d n)
  have hD : ∀ᶠ n in atTop, 24^4 ≤ d n := tendsto_atTop.1 hd _
  have hex : ∀ᶠ n in atTop, ∃ τ x, P n τ x := by
    filter_upwards [hD,hreg,hC] with n hn hR hB
    obtain ⟨x,τ,hx,hxU,hτ,hτU,hm,hτd,_,hδ,hδU⟩ :=
      exists_mesoscopic_activity (H n) hq hn (hord n) hR
    have hd' : (1:ℝ) < d n := by exact_mod_cast (show 1 < d n by omega)
    have hL : 0 < Real.log (d n:ℝ) := Real.log_pos hd'
    refine ⟨τ,x,hτ,hτU,hx,hxU,hm,hτd,hδ,hδU.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hL.le
  have htot (n : ℕ) : ∃ τ x, (∃ τ x, P n τ x) → P n τ x := by
    by_cases h : ∃ τ x, P n τ x
    · obtain ⟨τ,x,hx⟩ := h
      exact ⟨τ,x,fun _ => hx⟩
    · exact ⟨1,1,fun h' => (h h').elim⟩
  choose τ x hP using htot
  have hPX : ∀ᶠ n in atTop, P n (τ n) (x n) := hex.mono hP
  have hdR : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hτT : Tendsto τ atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [hPX,(tendsto_atTop.1 hdR) (B^2)] with n h hn
    by_contra hnB
    have hi := pow_lt_pow_left₀ (lt_of_not_ge hnB) h.1.le (by norm_num : (2:ℕ) ≠ 0)
    exact (not_lt_of_ge (hn.trans h.2.2.2.2.2.1)) hi
  have hlogT : Tendsto (fun n => Real.log (d n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hdR
  have hδT : Tendsto (fun n => δ n (x n)) atTop (𝓝 0) := by
    have hTail := hlogT.inv_tendsto_atTop.const_mul (4*C)
    have H' : Tendsto (fun n => 4*C/Real.log (d n:ℝ)) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,mul_zero,div_eq_mul_inv] using hTail
    exact squeeze_zero' (hPX.mono fun n h => h.2.2.2.2.2.2.1)
      (hPX.mono fun n h => h.2.2.2.2.2.2.2) H'
  have htT := (tendsto_pow_floor_geometric 10 (show (0:ℝ) < 3/7 by norm_num)
    (show (3:ℝ)/7 < 1 by norm_num)).comp hτT
  have hTot := (hδT.const_mul 7200).add (htT.const_mul (8*(q:ℝ)^2))
  refine ⟨τ,x,?_,?_⟩
  · exact hPX.mono fun n h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · apply squeeze_zero' _ _ (by simpa only [mul_zero,add_zero,Function.comp_def] using hTot)
    · exact hPX.mono fun n h => div_nonneg
        (gibbsMean_degreeTriangle_nonneg (H n) h.2.2.1.le) (by have hτ' := h.1; positivity)
    · filter_upwards [hPX,hD,hreg,(tendsto_atTop.1 hτT) 1] with n hp hd' hreg' hτ'
      exact mesoscopic_energy_le (H n) hq (by omega) (hord n) hreg' hp.2.2.1 hp.2.2.2.1 hτ'
        hp.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1

#print axioms exists_vanishing_mesoscopic_energy

end KiwiLean.R552
