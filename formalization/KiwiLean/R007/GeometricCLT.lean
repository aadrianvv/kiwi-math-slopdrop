import KiwiLean.R007.GeometricRow
/-! Quantitative normal approximation on the central window. The
weights are arbitrary real variance-normalized directions, not just
weights for a single endpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology

theorem normalized_weight_energy {d:ℕ} (p:Fin d→unitInterval) (hp:∀i,p i≠0)
    (w:Fin d→ℝ) {ρ:ℝ} (hρ:0<ρ) (hr:∀i,ρ≤1-(p i:ℝ))
    (hV:∑i,w i^2*geoVar (p i)=1) : ∑i,w i^2≤1/ρ := by
  apply (le_div_iff₀ hρ).mpr
  rw [sum_mul,←hV]
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left ((hr i).trans (geoVar_lower _ (hp i))) (sq_nonneg _)

theorem normalized_row_error {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ) (t:ℝ)
    {δ ρ ε:ℝ} (hd:0<δ) (hρ:0<ρ) (he:0≤ε)
    (hp:∀i,δ≤(p i:ℝ)) (hr:∀i,ρ≤1-(p i:ℝ)) (hw:∀i,|w i|≤ε)
    (hV:∑i,w i^2*geoVar (p i)=1) (hε:(t^2/2)*(ε^2)*(1/δ^2)≤1) :
    ‖(∫ x,phase (t*centeredStatistic p w x) ∂blockLaw p) -
      (Real.exp (-(t^2/2)):ℂ)‖ ≤
      (((4+Real.exp 1)*|t|^3*(7/δ^3))*ε + (t^2/2*(1/δ^2))^2*ε^2) / ρ := by
  have hn(i):p i≠0 := by intro H; have hh := hp i; rw [H] at hh; simpa using not_lt_of_ge hh hd
  let V (i:Fin d) := (t*w i)^2/2*geoVar (p i)
  have wsmall i : (w i)^2≤ε^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
  have vbound i : V i≤(t^2/2*(1/δ^2))*w i^2 := by
    calc
      _ = (t^2/2*(w i)^2)*geoVar (p i) := by dsimp [V];ring
      _ ≤ (t^2/2*(w i)^2)*(1/δ^2) := mul_le_mul_of_nonneg_left (geoVar_upper _ hd (hp i)) (by positivity)
      _ = _ := by ring
  have vone i : V i≤1 := (vbound i).trans (by
    calc
      _ ≤ (t^2/2*(1/δ^2))*ε^2 := mul_le_mul_of_nonneg_left (wsmall i) (by positivity)
      _ = (t^2/2)*ε^2*(1/δ^2) := by ring
      _ ≤ 1 := hε)
  have vtotal : (∑i,V i)=t^2/2 := by
    calc
      _ = ∑i,(t^2/2)*(w i^2*geoVar (p i)) := sum_congr rfl fun i _=>by dsimp [V]; ring
      _ = _ := by rw [←mul_sum,hV,mul_one]
  have B := geometric_row_error p hn w t vone
  change _ ≤ ∑i, ((4+Real.exp 1)*|t*w i|^3*(7/(p i:ℝ)^3)+(V i)^2) at B
  change ‖_- (Real.exp (-(∑i,V i)):ℂ)‖ ≤ _ at B
  rw [vtotal] at B
  let K := ((4+Real.exp 1)*|t|^3*(7/δ^3))*ε + (t^2/2*(1/δ^2))^2*ε^2
  have K0 : 0≤K := by dsimp [K];positivity
  have sqbound i : (V i)^2 ≤ (t^2/2*(1/δ^2))^2*ε^2*w i^2 := by
    have H := pow_le_pow_left₀ (mul_nonneg (by positivity) (geoVar_nonneg _) : 0≤V i) (vbound i) 2
    calc
      _ ≤ _ := H
      _ = (t^2/2*(1/δ^2))^2*(w i)^2*(w i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wsmall i) (sq_nonneg _)) (sq_nonneg _)
  have cbound i : (4+Real.exp 1)*|t*w i|^3*(7/(p i:ℝ)^3) ≤
      ((4+Real.exp 1)*|t|^3*(7/δ^3))*ε*(w i)^2 := by
    have h3 : 7/(p i:ℝ)^3 ≤ 7/δ^3 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hd.le (hp i) 3)
    have hw3 : |w i|^3 ≤ ε*(w i)^2 := by
      calc
        _ = |w i| * (w i)^2 := by rw [←sq_abs (w i)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    rw [abs_mul,mul_pow]
    calc
      _ ≤ (4+Real.exp 1)*(|t|^3*(ε*(w i)^2))*(7/δ^3) := by
        have pp := (p i).property.1
        gcongr
      _ = _ := by ring
  refine B.trans ?_
  calc
    _ ≤ ∑i,K*(w i)^2 := sum_le_sum fun i _=>by
      have hh := add_le_add (cbound i) (sqbound i)
      dsimp [K]; linarith only [hh]
    _ = K*(∑i,w i^2) := (mul_sum ..).symm
    _ ≤ K*(1/ρ) := mul_le_mul_of_nonneg_left (normalized_weight_energy p hn w hρ hr hV) K0
    _ = _ := by dsimp [K];ring

/-- CLT of the true centered Boltzmann counts at every fixed frequency,
uniform over varying terminal rows with success bounded away from 0,1. -/
theorem geometric_diffuse_row_tendsto {d:ℕ→ℕ} (p:∀n,Fin (d n)→unitInterval) (w:∀n,Fin (d n)→ℝ)
    (ε:ℕ→ℝ) {δ ρ:ℝ} (hd:0<δ) (hρ:0<ρ) (he:∀n,0≤ε n) (hlim:Tendsto ε atTop (𝓝 0))
    (hp:∀n i,δ≤(p n i:ℝ)) (hr:∀n i,ρ≤1-(p n i:ℝ)) (hw:∀n i,|w n i|≤ε n)
    (hV:∀n,∑i,w n i^2*geoVar (p n i)=1) (t:ℝ) :
    Tendsto (fun n=>∫ x,phase (t*centeredStatistic (p n) (w n) x) ∂blockLaw (p n)) atTop
      (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
  have zl : Tendsto (fun n=>(t^2/2)*(ε n)^2*(1/δ^2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul] using ((hlim.pow 2).const_mul (t^2/2)).mul_const (1/δ^2)
  have hε : ∀ᶠ n in atTop, (t^2/2)*(ε n)^2*(1/δ^2)≤1 := zl.eventually (Iic_mem_nhds zero_lt_one)
  have zz : Tendsto (fun n =>
    ((((4+Real.exp 1)*|t|^3*(7/δ^3))*ε n + (t^2/2*(1/δ^2))^2*(ε n)^2)/ρ)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,zero_div] using ((hlim.const_mul ((4+Real.exp 1)*|t|^3*(7/δ^3))).add
      ((hlim.pow 2).const_mul ((t^2/2*(1/δ^2))^2))).div_const ρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
    (hε.mono fun n hh=>normalized_row_error (p n) (w n) t hd hρ (he n) (hp n) (hr n) (hw n) (hV n) hh) zz

#print axioms normalized_row_error
#print axioms geometric_diffuse_row_tendsto
end KiwiLean.R007.BlockFourier
