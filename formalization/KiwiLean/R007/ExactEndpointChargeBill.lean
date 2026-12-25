import KiwiLean.R007.ExactEndpointPacket
import KiwiLean.R007.PacketMomentTensor
import Mathlib.Probability.HasLaw
/-! Genuine physical endpoint tails *relative* to rare Gaussian
acceptance. The packet cost is evaluated in the original product law;
none of the increments need be independent after the wall is imposed.
The estimates apply to the actual paired sampler or any other encoder
with its same law and local L² operator bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Gaussian
open scoped ENNReal NNReal Classical

theorem scalar_packet_bill {S:Type*} [MeasurableSpace S] {ν μ:Measure S}
    {K:ℝ≥0∞}(bill:PacketL2Bill ν μ K)(F:S→ℝ)(fm:Measurable F)(fi:MemLp F 2 μ)
    {B:ℝ}(bp:0≤B)(bd:(∫x,(F x)^2 ∂μ)≤B):
    (∫⁻x,ENNReal.ofReal |F x| ∂ν)≤K*ENNReal.ofReal (√B):=by
  let G:=fun x=>ENNReal.ofReal |F x|
  have H:=bill G (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp fm))
  have E(x:S):G x^(2:ℝ)=ENNReal.ofReal ((F x)^2):=by
    simp only [G,ENNReal.rpow_ofNat,←ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp_rw [E] at H
  rw [←ofReal_integral_eq_lintegral_ofReal fi.integrable_sq (ae_of_all _ (fun x=>sq_nonneg _))] at H
  exact H.trans (mul_le_mul_right ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal bd) (by norm_num:0≤1/(2:ℝ))).trans_eq
    (by rw [ENNReal.ofReal_rpow_of_nonneg bp (by norm_num),Real.sqrt_eq_rpow])) _)

theorem moment_inventory {n:ℕ} (h:Fin n→ℝ) (hp:∀i,0<h i) (w:Fin n→ℝ):
    MemLp (fun z:ArrayPair n=>∑i,w i*((z.2 i:ℝ)-(z.1 i:ℝ))) 2 ((wing h hp).prod (wing h hp)):=by
  let G:=fun i:Fin n=>geometricMeasure (expSuccess (h i) (hp i))
  have V (i:Fin n):MemLp (fun x:Fin n→ℕ=>(x i:ℝ)) 2 (wing h hp):=by
    have B:MemLp (fun m:ℕ=>(m:ℝ)) 2 (G i):=(memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).mpr (geom_integrable_pow _ (expSuccess_ne _ _) 2)
    exact B.comp_measurePreserving (measurePreserving_eval G i)
  apply memLp_finsetSum univ; intro i _
  exact (((V i).comp_snd (wing h hp)).sub ((V i).comp_fst (wing h hp))).const_mul _

theorem actual_endpoint_charges {S:Type*} [MeasurableSpace S] {ν μ:Measure S}
    {K:ℝ≥0∞}(bill:PacketL2Bill ν μ K){M:ℝ}(mp:0<M){L n:ℕ}(lp:0<L)(nl:n≤L)
    (out:S→ArrayPair n) (law:MeasurePreserving out μ
      ((wing (@temp M L n) (rate_pos mp lp)).prod (wing (@temp M L n) (rate_pos mp lp)))):
    (∫⁻x,ENNReal.ofReal |countPart (out x)| ∂ν)≤K*ENNReal.ofReal (√(6*M^2/(L:ℝ))) ∧
    (∫⁻x,ENNReal.ofReal |areaPart L (out x)| ∂ν)≤K*ENNReal.ofReal (√(6*M^2*n)):=by
  let h:=@temp M L n
  let hp:=@rate_pos M mp L n lp
  have B:=outer_packet_energy mp lp nl
  have C:MemLp (@countPart n) 2 ((wing h hp).prod (wing h hp)):=by
    change MemLp (fun z:ArrayPair n=>∑i:Fin n,((z.2 i:ℝ)-(z.1 i:ℝ))) 2 _
    simpa only [one_mul] using moment_inventory h hp (fun _=>1)
  have A:MemLp (@areaPart L n) 2 ((wing h hp).prod (wing h hp)):=moment_inventory h hp (fun i=>(addr L i:ℝ))
  have use (F:ArrayPair n→ℝ) (I:MemLp F 2 ((wing h hp).prod (wing h hp))) {c:ℝ}(hc:0≤c)
      (sm:(∫z,(F z)^2 ∂(wing h hp).prod (wing h hp))≤c):
      (∫⁻x,ENNReal.ofReal |F (out x)| ∂ν)≤K*ENNReal.ofReal (√c):=by
    apply scalar_packet_bill bill _ ((measurable_of_countable F).comp law.measurable)
      (I.comp_measurePreserving law) hc
    exact (law.hasLaw.integral_comp (measurable_of_countable (fun z=>(F z)^2)).aestronglyMeasurable).trans_le sm
  exact ⟨use _ C (by positivity) B.1,use _ A (by positivity) B.2⟩

#print axioms actual_endpoint_charges
end KiwiLean.R007.BlockFourier.EndpointPacket
