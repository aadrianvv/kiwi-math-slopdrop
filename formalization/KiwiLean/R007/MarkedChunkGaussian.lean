import KiwiLean.R007.GeometricFiniteFourth
import KiwiLean.R007.PairedStatisticLift
import KiwiLean.R033.QuantileTransport
/-! Quantitative same-space coupling of an actual heterogeneous
geometric-count block to a Gaussian statistic on any marked standard
Borel space. Both entire original distributions (not only the sums)
are preserved. All actual fourth moments are finite. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033

def geometricChunk (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ):Measure ℝ:=
  arraySumLaw (fun j=>letterLaw (p j) (w j)) d
instance (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ):IsProbabilityMeasure (geometricChunk p w d):=by
  unfold geometricChunk;infer_instance
def thirdBudget (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ):ℝ:=
    ∑i∈range d,(|w i|^3*(7/(p i:ℝ)^3)+(sqrt (letterVariance (p i) (w i):ℝ))^3*
      (∫z,|z|^3 ∂gaussianReal 0 1))

theorem smooth_as_step (μ:Measure ℝ) (r y:ℝ):
    smoothedCDF μ r y = stepAvg μ (y/r) (-1/r) := by
  apply integral_congr_ae;filter_upwards with z
  congr 1;ring

theorem geometric_window_cdf (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ) (nz:∀j,p j≠0)
    (std:∑j∈range d,letterVariance (p j) (w j)=1) (r:ℝ) (rp:0<r) (x:ℝ):
    |cdf (geometricChunk p w d) x-cdf (gaussianReal 0 1) x| ≤
      ((4/3:ℝ)*|-1/r|^3)*thirdBudget p w d+3*r := by
  apply kolmogorov_of_smooth _ rp
  intro y
  rw [smooth_as_step,smooth_as_step]
  have H:=geometric_array_price p nz w d (y/r) (-1/r)
  change |stepAvg _ _ _-stepAvg (arraySumLaw (fun i=>gaussianReal 0 (letterVariance (p i) (w i))) d) _ _|≤_ at H
  rw [gaussian_array_total,std] at H
  exact H

theorem actual_geometric_chunk_lift {Y:Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (p:ℕ→unitInterval) (w:ℕ→ℝ) (d:ℕ) (nz:∀j,p j≠0) (std:∑j∈range d,letterVariance (p j) (w j)=1)
    (k:ℕ) (kp:0<k) (r:ℝ) (rp:0<r)
    (μ:Measure Y) [IsProbabilityMeasure μ] (g:Y→ℝ) (hg:MeasurePreserving g μ (gaussianReal 0 1)):
    let f:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>w i.val)
    ∃Q:Measure ((ℝ×(Fin d→ℕ))×Y),IsProbabilityMeasure Q ∧
      MeasurePreserving (fun z:((ℝ×(Fin d→ℕ))×Y)=>z.1.2) Q (blockLaw (fun i:Fin d=>p i.val)) ∧
      MeasurePreserving Prod.snd Q μ ∧ (∫z,(f z.1.2-g z.2)^2 ∂Q) ≤
        (1+9*((∫x,x^4 ∂geometricChunk p w d)+(∫x,x^4 ∂gaussianReal 0 1)))/(k:ℝ)^2+
          6*(k:ℝ)^4*(((4/3:ℝ)*|-1/r|^3)*thirdBudget p w d+3*r) := by
  intro f
  let G:=gaussianReal 0 1
  let S:=geometricChunk p w d
  have V:MemLp (fun x:ℝ=>x) 4 S:=geometric_block_fourth p w d nz
  let A:=blockLaw (fun i:Fin d=>p i.val)
  let : IsProbabilityMeasure A:=by dsimp only [A,blockLaw];infer_instance
  let u:=quantVal S
  let v:=quantVal G
  have P:MeasurePreserving f A S:=physical_letter_statistic p w d
  obtain ⟨Q,hQ,h0,h1,h2,eq⟩:=lift_both_real_statistics quantUniform A μ u v f g
    (quant_meas _) (quant_meas _) P.measurable hg.measurable
    ((quantile_law _).map_eq.trans P.map_eq.symm) ((quantile_law _).map_eq.trans hg.map_eq.symm)
  have Hv: MemLp (fun x:ℝ=>x) 4 G:=memLp_id_gaussianReal' 4 (by norm_num)
  have even:Even (4:ℕ):=by decide
  have T:=quantile_grid_transport S G k kp (geometric_window_cdf p w d nz std r rp)
    (V.mono_exponent (by norm_num)) (Hv.mono_exponent (by norm_num))
    (by simpa only [Real.norm_eq_abs,even.pow_abs] using V.integrable_norm_pow' (p:=4))
    (by simpa only [Real.norm_eq_abs,even.pow_abs] using Hv.integrable_norm_pow' (p:=4))
  refine ⟨Q,hQ,h1,h2,?_⟩
  let F:=fun t:ℝ=>(u t-v t)^2
  have H:(∫z,(f z.1.2-g z.2)^2 ∂Q)=∫z,F z.1.1 ∂Q:=by
    apply integral_congr_ae;filter_upwards [eq] with z h; rw [h.1,h.2]
  rw [H]
  have J:Measurable F:=((quant_meas _).sub (quant_meas _)).pow_const 2
  have K:(∫z,F z.1.1 ∂Q)=∫x,F x ∂quantUniform:=by
    conv_rhs=>rw [←h0.map_eq,integral_map h0.measurable.aemeasurable J.aestronglyMeasurable]
  rw [K];exact T

#print axioms geometric_window_cdf
#print axioms actual_geometric_chunk_lift
end KiwiLean.R007.BlockFourier
