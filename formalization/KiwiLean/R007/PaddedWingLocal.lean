import KiwiLean.R007.SmallChargePadding
import KiwiLean.R007.TerminalLocalLimit
import KiwiLean.R007.FullWingGaussian
/-! Two independent copies of an entire consecutive wing, with a genuine lattice LLT. In particular it applies when the first success
probabilities tend to zero; the left half is not discarded. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

theorem padded_wing_local_limit (κ:ℕ→Measure ℕ) [∀j,IsProbabilityMeasure (κ j)]
    (N b n:ℕ→ℕ) (p:∀k,Fin (2*N k)→unitInterval)
    (hN:∀k,1≤N k) (hdiv:Tendsto N atTop atTop) (hn:∀k i,p k i≠0)
    {ρ a B ξ:ℝ} (hρ:0<ρ) (ha:0<a) (hB:0<B)
    (hr:∀k i,ρ≤1-(p k i:ℝ))
    (hl:∀k i,a≤scaleWeights (N k) (b k) i/(p k i:ℝ))
    (hu:∀k i,scaleWeights (N k) (b k) i/(p k i:ℝ)≤B)
    (moment:∀k,Integrable (fun j:ℕ=>(j:ℝ)) (κ k))
    (small:Tendsto (fun k=>(∫j,(j:ℝ) ∂κ k)/terminalSd (N k) (b k) (p k)) atTop (𝓝 0))
    (hoff:Tendsto (fun k=>(2*chargeMean (b k) (p k)-(n k:ℝ))/terminalSd (N k) (b k) (p k)) atTop (𝓝 ξ)) :
    Tendsto (fun k=>terminalSd (N k) (b k) (p k)*(sumChargeLaw (doubleChargeLaw (chargeLaw (b k) (p k))) (κ k)).real {n k})
      atTop (𝓝 ((Real.sqrt (2:ℝ))⁻¹*(Real.sqrt (2*Real.pi)*Real.exp (-(ξ/Real.sqrt 2)^2/2))/(2*Real.pi))) := by
  let V (k:ℕ) := rowVariance (p k) (scaleWeights (N k) (b k))
  let s (k:ℕ) := terminalSd (N k) (b k) (p k)
  let A:=2*B^2
  have A0:0<A:=by dsimp [A];positivity
  have K k:(1:ℝ)≤N k:=by exact_mod_cast hN k
  have Kp k:0<(N k:ℝ):=by linarith [K k]
  have U k:V k≤A*(N k:ℝ):=by
    have H:=(ratio_variance_bounds _ _ ha.le hρ.le (hr k) (hl k) (hu k)).2
    simpa only [Nat.cast_mul,Nat.cast_ofNat,A,mul_left_comm,mul_comm,mul_assoc] using H
  have L k:(N k:ℝ)*(2*(a^2*ρ))≤V k:=by
    have H:=(ratio_variance_bounds _ _ ha.le hρ.le (hr k) (hl k) (hu k)).1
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
  have clt (t:ℝ) := bounded_ratio_rows (d:=fun k=>2*N k) (fun k=>by have := hN k;omega)
    (tendsto_atTop_mono (fun k=>by omega : ∀k,N k≤2*N k) hdiv)
    p hn (fun k=>scaleWeights (N k) (b k)) ha hB.le hρ hr hl hu t
  have cent (t:ℝ) : Tendsto (fun k=>∫ x,phase (t*centeredStatistic (p k)
      (fun i=>((b k:ℝ)+i.val)/s k) x) ∂blockLaw (p k))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
    have eqw (k) : (fun i:Fin (2*N k)=>((b k:ℝ)+i.val)/s k) =
        (fun i=>(scaleWeights (N k) (b k) i)/Real.sqrt (V k)) := by
      funext i;rw [ss];dsimp [scaleWeights];ring
    simp_rw [eqw];exact clt t
  have H := local_at_profile (fun k=>sumChargeLaw (doubleChargeLaw (chargeLaw (b k) (p k))) (κ k)) n s R q (fun t=>shiftedProfile (ξ/Real.sqrt 2) (Real.sqrt 2*t))
    (a:=ρ/(128*A)) (by positivity) s0 Rp RNy RN (fun k=>(Real.exp_pos _).le) qt
    (fun k z hz=>((padded_modulus _ _ _ _).trans (double_atom_modulus _ _ _)).trans (normalized_arc_near (N k) (b k) (hN k) (p k) (hn k) hρ (s0 k) A0
      (hr k) (ssq k) (n k) z hz (hz.trans (RNy k))))
    (fun k z hz hny=>((padded_modulus _ _ _ _).trans (double_atom_modulus _ _ _)).trans (normalized_arc_far (N k) (b k) (hN k) (p k) (hn k) hρ (s0 k)
      (hr k) (n k) z hz hny))
    (fun t=>pad_centered_limit _ κ n s s0 moment small (iid_shifted_profile b n p s hoff cent t))
  rwa [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity:0<Real.sqrt 2)),smul_eq_mul,integral_shiftedProfile] at H

#print axioms padded_wing_local_limit
end KiwiLean.R007.BlockFourier
