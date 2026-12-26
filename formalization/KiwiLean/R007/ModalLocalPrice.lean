import KiwiLean.R007.CentralEvenSide
import KiwiLean.R007.ModalWingMoments
/-! Full one-wing local prices at prescribed nearly central charges,
including either rounded half of the two-wing area at the even mode. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped Topology

theorem modal_local_price (N z:ℕ→ℕ) (h:∀j,0<N j) (div:Tendsto N atTop atTop)
    {A:ℝ} (offset:∀ᶠj in atTop,|chargeMean 1 (modalSuccess (N j) (h j))-(z j:ℝ)|≤A*(N j:ℝ)):
    Tendsto (fun j=>modalStd (N j) (h j)*(chargeLaw 1 (modalSuccess (N j) (h j))).real {z j})
      atTop (𝓝 (sqrt (2*Real.pi)/(2*Real.pi))) := by
  let V j:=modalVar (N j) (h j)
  let M j:=modeScale (2*N j)
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  have NN (j):0<(N j:ℝ):=by exact_mod_cast h j
  have P j:0<M j:=modeScale_pos (by have:=h j;omega)
  have C:0<(2/Real.log 2)^2:=by positivity
  have down j:(N j:ℝ)*(2/Real.log 2)^2≤V j:=by
    have H:=(modal_variance_scale (N j) (h j)).1
    change _≤V j at H
    linarith only [H]
  have V0 j:0<V j:=(mul_pos (NN j) C).trans_le (down j)
  have Vi:Tendsto V atTop atTop:=tendsto_atTop_mono down
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp div).atTop_mul_const C)
  have sqT:=Real.tendsto_sqrt_atTop.comp Vi
  have R:Tendsto (fun j=>(chargeMean 1 (modalSuccess (N j) (h j))-(z j:ℝ))/modalStd (N j) (h j)) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have root:Tendsto (fun j=>A/sqrt (V j)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop sqT
    refine squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) ?_ root
    filter_upwards [offset] with j hj
    change |(chargeMean 1 (modalSuccess (N j) (h j))-(z j:ℝ))/modalStd (N j) (h j)|≤A/sqrt (V j)
    rw [abs_div,abs_of_pos (show 0<modalStd (N j) (h j) from mul_pos (NN j) (Real.sqrt_pos.mpr (V0 j)))]
    change _/((N j:ℝ)*sqrt (V j))≤A/sqrt (V j)
    exact (div_le_div_iff₀ (mul_pos (NN j) (Real.sqrt_pos.mpr (V0 j))) (Real.sqrt_pos.mpr (V0 j))).mpr
      (by calc _≤(A*(N j:ℝ))*sqrt (V j):=mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _)
              _=_:=by ring)
  have ratio j:M j=(2/Real.log 2)*(N j:ℝ):=by dsimp [M,modeScale];push_cast;ring
  have B:=full_boltzmann_lattice_local_limit N (fun _=>0) z M P (fun j=>h j) div
    (u:=2/Real.log 2) (v:=2/Real.log 2) (B:=Real.log 2) (ξ:=0)
    (div_pos (by norm_num) L) (div_pos (by norm_num) L) L
    (fun j=>(ratio j).ge) (fun j=>(ratio j).le) (fun j=>by
      push_cast;rw [ratio];field_simp;linarith)
  let pp (j:ℕ) (i:Fin (2*N j)):=geomSuccess (boltzTilt (M j) (P j)) (0+i.val)
  have Q (j:ℕ):pp j=modalSuccess (N j) (h j):=by
    funext i;dsimp only [pp];rw [Nat.zero_add];rfl
  change (Tendsto (fun j=>(chargeMean 1 (pp j)-(z j:ℝ))/terminalSd (N j) 1 (pp j)) atTop (𝓝 0)) →
    Tendsto (fun j=>terminalSd (N j) 1 (pp j)*(chargeLaw 1 (pp j)).real {z j}) atTop
      (𝓝 (sqrt (2*Real.pi)*exp (-(0:ℝ)^2/2)/(2*Real.pi))) at B
  simp_rw [Q] at B
  simpa only [modalStd,zero_pow (by decide : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one] using B R

#print axioms modal_local_price
end KiwiLean.R007.Switch
