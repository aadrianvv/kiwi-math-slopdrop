import KiwiLean.R007.TerminalArcs
import KiwiLean.R007.ShiftedGaussian
import KiwiLean.R007.BoltzmannCLT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
/-! Full unconditioned local CLT for a terminal consecutive integer
window of independent geometric counts. All probabilities in the
conclusion are literal integer point masses of their weighted sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

def scaleWeights (N b:ℕ) (i:Fin (2*N)) : ℝ := ((b:ℝ)+i.val)/N
def terminalSd (N b:ℕ) (p:Fin (2*N)→unitInterval) : ℝ :=
  (N:ℝ) * Real.sqrt (rowVariance p (scaleWeights N b))

theorem rowVariance_upper {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ)
    {δ B:ℝ} (hd:0<δ) (hp:∀i,δ≤(p i:ℝ)) (_hB:0≤B)
    (hw:∀i,0≤w i) (hW:∀i,w i≤B) :
    rowVariance p w ≤ (d:ℝ)*(B^2*(1/δ^2)) := by
  calc
    _ ≤ ∑_i:Fin d,B^2*(1/δ^2) := sum_le_sum fun i _=>mul_le_mul
      (pow_le_pow_left₀ (hw i) (hW i) 2) (geoVar_upper _ hd (hp i)) (geoVar_nonneg _) (sq_nonneg _)
    _ = _ := by simp

theorem terminal_local_limit (N b n:ℕ→ℕ) (p:∀k,Fin (2*N k)→unitInterval)
    (hN:∀k,1≤N k) (hdiv:Tendsto N atTop atTop)
    {δ ρ a B ξ:ℝ} (hδ:0<δ) (hρ:0<ρ) (ha:0<a) (hB:0<B)
    (hp:∀k i,δ≤(p k i:ℝ)) (hr:∀k i,ρ≤1-(p k i:ℝ))
    (hw:∀k i,a≤scaleWeights (N k) (b k) i) (hW:∀k i,scaleWeights (N k) (b k) i≤B)
    (hoff:Tendsto (fun k=>(chargeMean (b k) (p k)-(n k:ℝ))/terminalSd (N k) (b k) (p k)) atTop (𝓝 ξ)) :
    Tendsto (fun k=>terminalSd (N k) (b k) (p k)*(chargeLaw (b k) (p k)).real {n k})
      atTop (𝓝 (Real.sqrt (2*Real.pi)*Real.exp (-ξ^2/2)/(2*Real.pi))) := by
  let V (k:ℕ) := rowVariance (p k) (scaleWeights (N k) (b k))
  let s (k:ℕ) := terminalSd (N k) (b k) (p k)
  let A := 2*(B^2*(1/δ^2))
  have A0 : 0<A := by dsimp [A];positivity
  have K k : (1:ℝ)≤N k := by exact_mod_cast hN k
  have Kp k : 0<(N k:ℝ) := by linarith [K k]
  have hn k i : p k i≠0 := by intro H;have q:=hp k i;rw [H] at q;exact not_lt_of_ge q hδ
  have U k : V k ≤ A*(N k:ℝ) := by
    have H := rowVariance_upper (p k) (scaleWeights (N k) (b k)) hδ (hp k) hB.le
      (fun i=>ha.le.trans (hw k i)) (hW k)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,A,mul_left_comm,mul_comm,mul_assoc] using H
  have L k : (N k:ℝ)*(2*(a^2*ρ)) ≤ V k := by
    have H := rowVariance_lower (p k) (hn k) (scaleWeights (N k) (b k)) ha.le hρ.le (hr k) (hw k)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm,mul_comm,mul_assoc] using H
  have v0 k : 0<V k := (mul_pos (Kp k) (by positivity)).trans_le (L k)
  have ss k : s k=(N k:ℝ)*Real.sqrt (V k) := rfl
  have s0 k : 0<s k := by rw [ss];exact mul_pos (Kp k) (Real.sqrt_pos.mpr (v0 k))
  have ssq k : s k^2 ≤ A*(N k:ℝ)^3 := by
    rw [ss,mul_pow,Real.sq_sqrt (v0 k).le]
    calc
      _ ≤ (N k:ℝ)^2*(A*(N k:ℝ)) := mul_le_mul_of_nonneg_left (U k) (sq_nonneg _)
      _ = _ := by ring
  have easyS k : s k ≤ (A+1)*(N k:ℝ)^2 := by
    have q := Real.sq_sqrt (v0 k).le
    have a1 : Real.sqrt (V k) ≤ V k+1 := by nlinarith [sq_nonneg (Real.sqrt (V k)-1)]
    rw [ss];have B' := mul_le_mul_of_nonneg_left (a1.trans (show V k+1≤A*(N k:ℝ)+1 by linarith only [U k])) (Kp k).le
    nlinarith only [B',mul_nonneg (Kp k).le (sub_nonneg.mpr (K k))]
  let R (k:ℕ) := 2*s k/(N k:ℝ)
  have Rs k : R k=2*Real.sqrt (V k) := by dsimp [R];rw [ss];field_simp [(Kp k).ne']
  have Rp k : 0<R k := by rw [Rs]; positivity [v0 k]
  have RNy k : R k≤Real.pi*s k := by
    have hπ := Real.pi_gt_three
    calc
      _ ≤ 2*s k := div_le_self (by positivity [s0 k]) (K k)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (s0 k).le
  have HNreal := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hdiv
  have VN : Tendsto V atTop atTop := tendsto_atTop_mono L (HNreal.atTop_mul_const (by positivity : 0<2*(a^2*ρ)))
  have RN : Tendsto R atTop atTop := by
    simp_rw [funext Rs]
    exact (Real.tendsto_sqrt_atTop.comp VN).const_mul_atTop (by norm_num)
  let q (k:ℕ):=Real.exp (-(ρ*(N k:ℝ)/32))
  have qt : Tendsto (fun k=>(2*Real.pi*s k)*q k) atTop (𝓝 0) := by
    have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (ρ/32) (by positivity)).comp HNreal
    have h2 : Tendsto (fun k=>(N k:ℝ)^2*q k) atTop (𝓝 0) := by
      convert H using 1
      funext k;dsimp [q];rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast];ring
    apply squeeze_zero (fun k=>by dsimp [q];positivity [s0 k]) ?_ (by
      simpa only [mul_zero] using h2.const_mul ((2*Real.pi)*(A+1)))
    intro k;dsimp only [q]
    calc
      _ ≤ (2*Real.pi*((A+1)*(N k:ℝ)^2))*Real.exp (-(ρ*(N k:ℝ)/32)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (easyS k) (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have clt (t:ℝ) := bounded_geometric_rows (d:=fun k=>2*N k) (fun k=>by have := hN k;omega)
    (tendsto_atTop_mono (fun k=>by omega : ∀k,N k≤2*N k) hdiv)
    p (fun k=>scaleWeights (N k) (b k)) hδ hρ ha hB.le hp hr hw hW t
  have cent (t:ℝ) : Tendsto (fun k=>∫ x,phase (t*centeredStatistic (p k)
      (fun i=>((b k:ℝ)+i.val)/s k) x) ∂blockLaw (p k))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
    have eqw (k) : (fun i:Fin (2*N k)=>((b k:ℝ)+i.val)/s k) =
        (fun i=>(scaleWeights (N k) (b k) i)/Real.sqrt (V k)) := by
      funext i;rw [ss];dsimp [scaleWeights];ring
    simp_rw [eqw];exact clt t
  have H := local_at_profile (fun k=>chargeLaw (b k) (p k)) n s R q (shiftedProfile ξ)
    (a:=ρ/(128*A)) (by positivity) s0 Rp RNy RN (fun k=>(Real.exp_pos _).le) qt
    (fun k z hz=>normalized_arc_near (N k) (b k) (hN k) (p k) (hn k) hρ (s0 k) A0
      (hr k) (ssq k) (n k) z hz (hz.trans (RNy k)))
    (fun k z hz hny=>normalized_arc_far (N k) (b k) (hN k) (p k) (hn k) hρ (s0 k)
      (hr k) (n k) z hz hny)
    (shifted_atom_characteristic b n p s hoff cent)
  rwa [integral_shiftedProfile] at H

#print axioms terminal_local_limit
end KiwiLean.R007.BlockFourier
