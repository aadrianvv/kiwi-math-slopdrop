import KiwiLean.R007.ExactMacroWingChernoff
import KiwiLean.R007.ExactJointLateReserve
/-! Genuine exponential slope tails after BOTH exact-area constraints.
Unlike an unconditioned Chernoff bound, the same estimate retains both
independent local lattice prices, for every demanded pair of areas in
the original early split, even under an arbitrary joint late cut test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Temperature
open scoped ENNReal

theorem scaled_terminal_count_tail {M a B R:ℝ}(big:1≤M)(ap:0<a){L w:ℕ}
    (cut:a*M≤(L:ℝ)+1)(width:(w:ℝ)≤B*M)(v:Fin w→ℝ)(hv:∀i,|v i|≤1):
    (tailWingLaw (boltzTilt M (zero_lt_one.trans_le big)) L w).real
      {z|R*sqrt M≤|lateObservable M L v z|}≤2*exp (B*macroVarianceCap a*a^2/8-a*R/2):=by
  have mp:=zero_lt_one.trans_le big
  have sp:=sqrt_pos.mpr mp
  have sq:=sq_sqrt mp.le
  let t:=a/(2*sqrt M)
  have st:t≤a/2:=by
    apply div_le_div_of_nonneg_left ap.le (by norm_num)
    have S:1≤sqrt M:=(le_sqrt (by norm_num) mp.le).mpr (by simpa only[one_pow] using big)
    linarith
  apply (late_two_tails mp ap cut (show 0≤t by dsimp[t];positivity) st v hv (R*sqrt M)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have tR:t*(R*sqrt M)=a*R/2:=by dsimp[t];field_simp [sp.ne']
  rw [tR];apply sub_le_sub_right
  have cap:0≤macroVarianceCap a:=by unfold macroVarianceCap;positivity
  calc _ = (w:ℝ)*(macroVarianceCap a*t^2/2):=by ring
       _ ≤ (B*M)*(macroVarianceCap a*t^2/2):=mul_le_mul_of_nonneg_right width (by positivity [cap])
       _ = _:=by dsimp[t];rw [div_pow,mul_pow,sq];field_simp [mp.ne'];ring

theorem late_tail_with_both_areas {M a B R:ℝ}(big:1≤M)(ap:0<a)(C D:ℝ)
    (L N K w v n:ℕ)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(width:((2*N+w:ℕ):ℝ)≤B*M)
    (f:Fin (2*N+w)→ℝ)(hf:∀i,|f i|≤1)(x y:ArrayPair L)
    (E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    let bad: Set (Fin (2*N+w)→ℕ):={z|R*sqrt M≤|lateObservable M L f z|}
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v)))
      {z|z.1.1∈bad ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
      ≤(atomFee C N*atomFee D K)*ENNReal.ofReal (2*exp (B*macroVarianceCap a*a^2/8-a*R/2)):=by
  intro q bad
  have U:=(scaled_terminal_count_tail (R:=R) big ap cut width f hf)
  apply (both_shapes_bad_first M (zero_lt_one.trans_le big) C D L N K w v n Np Kp eN eK x y bad E).trans
  apply mul_le_mul' le_rfl
  exact (ofReal_measureReal (μ:=tailWingLaw q L (2*N+w)) (s:=bad) (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal U)

#print axioms late_tail_with_both_areas
end KiwiLean.R007.BlockFourier.MacroBridge
