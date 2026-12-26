import KiwiLean.R007.MixGaussianCells
/-! An independent endpoint-noise reserve inside the ACTUAL input of each
geometric sampler. Its complete unconditional Gaussian product law is
exactly unchanged. The coefficient error is bounded on each packet by
the same physical right-end cost already paid for temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def keepGain (b:ℝ):ℝ:=Real.sqrt (1-b^2)
def reserveGain (d i:ℕ):ℝ:=if i^2≤d then 0 else (i:ℝ)/((d:ℝ)+1)

theorem reserve_channel_size {d i:ℕ}(id: i≤d):
    0≤reserveGain d i ∧ reserveGain d i≤(i:ℝ)/((d:ℝ)+1) ∧ reserveGain d i≤1:=by
  unfold reserveGain
  by_cases e:i^2≤d
  · rw [ite_eq_left e];exact ⟨le_rfl,by positivity,zero_le_one⟩
  · rw [ite_eq_right e]
    exact ⟨by positivity,le_rfl,(div_le_one (by positivity)).2
      ((show (i:ℝ)≤d by exact_mod_cast id).trans (by linarith))⟩

theorem keep_gain_facts {b:ℝ}(b0:0≤b)(b1:b≤1):
    keepGain b^2+b^2=1 ∧ 0≤keepGain b ∧ keepGain b≤1 ∧ abs (keepGain b-1)≤b:=by
  have prod:=mul_nonneg b0 (sub_nonneg.mpr b1)
  have f:0≤1-b^2:=by nlinarith only [prod,b1]
  have H:keepGain b^2=1-b^2:=Real.sq_sqrt f
  have a:0≤keepGain b:=Real.sqrt_nonneg _
  have u:keepGain b≤1:=(sq_le_sq₀ a zero_le_one).mp (by nlinarith only [H,sq_nonneg b])
  have l:1-b≤keepGain b:=(sq_le_sq₀ (sub_nonneg.mpr b1) a).mp (by nlinarith only [H,prod])
  exact ⟨by linarith only [H],a,u,by rw [abs_of_nonpos (sub_nonpos.mpr u)];linarith only [l]⟩

theorem exact_rotated_noise (v:ℝ≥0){b:ℝ}(b0:0≤b)(b1:b≤1):
    let G:=gaussianReal 0 v
    MeasurePreserving (fun z:ℝ×ℝ=>keepGain b*z.1+b*z.2) (G.prod G) G:=by
  intro G
  let V (c:ℝ):NNReal:=NNReal.mk (c^2) (sq_nonneg c)*v
  have F(c:ℝ):MeasurePreserving (fun x:ℝ=>c*x) G (gaussianReal 0 (V c)):=by
    refine ⟨by fun_prop,?_⟩
    change (gaussianReal 0 v).map (c * ·)=_
    rw [gaussianReal_map_const_mul,mul_zero]
  have vv:V (keepGain b)+V b=v:=by
    apply NNReal.coe_injective
    change (keepGain b)^2*(v:ℝ)+b^2*(v:ℝ)=(v:ℝ)
    rw [←add_mul,(keep_gain_facts b0 b1).1,one_mul]
  have add:MeasurePreserving (fun z:ℝ×ℝ=>z.1+z.2)
      ((gaussianReal 0 (V (keepGain b))).prod (gaussianReal 0 (V b))) G:=by
    refine ⟨by fun_prop,?_⟩
    change gaussianReal 0 (V (keepGain b)) ∗ gaussianReal 0 (V b)=_
    rw [gaussianReal_conv_gaussianReal,zero_add,vv]
  exact add.comp ((F (keepGain b)).prod (F b))

theorem exact_rotated_cells {n:ℕ}(v:ℕ→ℝ≥0)(b:Fin n→ℝ)(b0:∀i,0≤b i)(b1:∀i,b i≤1):
    let G:=normalCells v n
    MeasurePreserving (fun z:(Fin n→ℝ)×(Fin n→ℝ)=>fun i=>keepGain (b i)*z.1 i+b i*z.2 i) (G.prod G) G:=by
  intro G
  let μ:=fun i:Fin n=>gaussianReal 0 (v i.val)
  have H:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ μ
  exact (measurePreserving_pi (fun i=>(μ i).prod (μ i)) μ (fun i=>exact_rotated_noise (v i.val) (b0 i) (b1 i))).comp H.symm

theorem thermal_rotate_cost {h b:ℝ}(hp:0<h)(h1:h≤1)(b0:0≤b)(b1:b≤1):
    abs (cellSD h*keepGain b-1)≤h+b ∧ abs (cellSD h*b)≤2*b:=by
  obtain ⟨_,ap,a1,ad⟩:=keep_gain_facts b0 b1
  have sd:=cell_sd_cost hp h1
  have d2:cellSD h≤2:=by linarith only [(le_abs_self (cellSD h-1)).trans sd,h1]
  constructor
  · have E:cellSD h*keepGain b-1=(cellSD h-1)*keepGain b+(keepGain b-1):=by ring
    rw [E]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg ap]
    exact add_le_add ((mul_le_mul_of_nonneg_left a1 (abs_nonneg _)).trans (by simpa only [mul_one] using sd)) ad
  · rw [abs_of_nonneg (mul_nonneg (cell_sd_positive hp).le b0)]
    exact mul_le_mul_of_nonneg_right d2 b0

#print axioms exact_rotated_cells
#print axioms thermal_rotate_cost
end KiwiLean.R007.Gaussian
