import Mathlib.Probability.HasLaw
import KiwiLean.R007.SmallChargePadding
import KiwiLean.R007.TerminalBridgeSplit
import KiwiLean.R007.ModalWingMoments
import KiwiLean.R007.UniformWingMoments
/-! Genuine finite full-wing charge and its leftover coordinates. The
padding in the lattice proof is an actual independent terminal packet,
not invented noise. One leftover cell in each wing has mean at most 2M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Finset Real
open scoped ENNReal MeasureTheory ProbabilityTheory

def packetLaw (q:Tilt)(k r:ℕ):Measure ℕ:=chargeLaw (k+1) (fun i:Fin r=>geomSuccess q (k+i.val))
instance (q:Tilt)(k r:ℕ):IsProbabilityMeasure (packetLaw q k r):=by unfold packetLaw;infer_instance
theorem packet_charge_law (q:Tilt)(k r:ℕ):
    MeasurePreserving (blockCharge (k+1):(Fin r→ℕ)→ℕ) (bridgePacket q k r) (packetLaw q k r):=
  ⟨measurable_of_countable _,rfl⟩
theorem packet_append_law (q:Tilt)(k a r:ℕ):
    packetLaw q k (a+r)=sumChargeLaw (packetLaw q k a) (packetLaw q (k+a) r):=by
  let t:=fun v:ℕ×ℕ=>v.1+v.2
  have B:=((packet_charge_law q k (a+r)).comp (append_shifted q k a r)).map_eq
  have K:MeasurePreserving t ((packetLaw q k a).prod (packetLaw q (k+a) r))
      (sumChargeLaw (packetLaw q k a) (packetLaw q (k+a) r)):=⟨by fun_prop,rfl⟩
  have C:=(K.comp ((packet_charge_law q k a).prod (packet_charge_law q (k+a) r))).map_eq
  rw [←B,←C];congr 1;funext z;exact append_charge k a r z.1 z.2

theorem atom_same_of_char (μ ν:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν](n:ℕ)
    (H:∀θ,chargeChar μ θ=chargeChar ν θ):μ.real {n}=ν.real {n}:=by
  have h (z:ℝ):atomIntegrand μ n z=atomIntegrand ν n z:=by
    change chargeChar μ z*_=chargeChar ν z*_;rw [H]
  have A:=scaled_atom_integral μ n (s:=1) zero_lt_one
  have B:=scaled_atom_integral ν n (s:=1) zero_lt_one
  simp_rw [h] at A
  exact mul_left_cancel₀ (by positivity:2*Real.pi≠0) (by simpa only [one_mul] using A.trans B.symm)

theorem padded_double_atom (q:Tilt)(k a r n:ℕ):
    (doubleChargeLaw (packetLaw q k (a+r))).real {n}=
    (sumChargeLaw (doubleChargeLaw (packetLaw q k a)) (doubleChargeLaw (packetLaw q (k+a) r))).real {n}:=by
  rw [packet_append_law]
  apply atom_same_of_char
  intro θ
  change (∫j,KiwiLean.R404.latticePhase θ j ∂doubleChargeLaw _)=_
  rw [char_double,char_sum]
  change chargeChar (sumChargeLaw _ _) θ ^2=(_:_)*_
  rw [char_sum]
  unfold chargeChar
  rw [char_double,char_double,mul_pow]

theorem packet_mean (q:Tilt)(k r:ℕ):
    let p:=fun i:Fin r=>geomSuccess q (k+i.val)
    Integrable (fun n:ℕ=>(n:ℝ)) (packetLaw q k r) ∧
       (∫n,(n:ℝ) ∂packetLaw q k r)=chargeMean (k+1) p:=by
  intro p
  let B:=bridgePacket q k r
  let W:=fun (i:Fin r)(x:Fin r→ℕ)=>(((k+1:ℕ):ℝ)+(i.val:ℝ))*(x i:ℝ)
  have law (i:Fin r):HasLaw (Function.eval i:(Fin r→ℕ)→ℕ) (geometricMeasure (p i)) B:=
    (measurePreserving_eval (fun j:Fin r=>geometricMeasure (p j)) i).hasLaw
  have H (i:Fin r):Integrable (W i) B:=by
    have I:Integrable (fun n:ℕ=>(n:ℝ)) (geometricMeasure (p i)):=by
      simpa using geom_integrable_pow (p i) (geomSuccess_ne_zero q _) 1
    exact ((law i).integrable_comp (f:=fun n:ℕ=>(n:ℝ)) I).const_mul _
  have E (i:Fin r):(∫x,W i x ∂B)=(((k+1:ℕ):ℝ)+(i.val:ℝ))*geoMean (p i):=by
    unfold W;rw [integral_const_mul]
    congr 1
    exact ((law i).integral_comp (f:=fun n:ℕ=>(n:ℝ)) (measurable_of_countable _).aestronglyMeasurable).trans
      (geom_mean _ (geomSuccess_ne_zero q _))
  have EQ:(fun x:Fin r→ℕ=>(blockCharge (k+1) x:ℝ))=fun x=>∑i,W i x:=by
    funext x;simp only [W,blockCharge,Nat.cast_sum,Nat.cast_mul,Nat.cast_add]
  have J:Integrable (fun x:Fin r→ℕ=>(blockCharge (k+1) x:ℝ)) B:=by
    rw [EQ];exact integrable_finsetSum _ (fun i _=>H i)
  have M:=packet_charge_law q k r
  constructor
  · rw [←M.map_eq];exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable M.measurable.aemeasurable).mpr J
  · change (∫n,(n:ℝ) ∂(B.map (blockCharge (k+1))))=_
    rw [integral_map M.measurable.aemeasurable (measurable_of_countable (fun n:ℕ=>(n:ℝ))).aestronglyMeasurable]
    rw [EQ,integral_finsetSum _ (fun i _=>H i)]
    exact sum_congr rfl fun i _=>E i

theorem double_mean (μ:Measure ℕ)[IsProbabilityMeasure μ]
    (H:Integrable (fun n:ℕ=>(n:ℝ)) μ):
    Integrable (fun n:ℕ=>(n:ℝ)) (doubleChargeLaw μ) ∧
      (∫n,(n:ℝ) ∂doubleChargeLaw μ)=2*(∫n,(n:ℝ) ∂μ):=by
  let f:=fun z:ℕ×ℕ=>z.1+z.2
  have mf:Measurable f:=by fun_prop
  have F:Integrable (fun z:ℕ×ℕ=>(z.1:ℝ)) (μ.prod μ):=measurePreserving_fst.integrable_comp_of_integrable H
  have G:Integrable (fun z:ℕ×ℕ=>(z.2:ℝ)) (μ.prod μ):=measurePreserving_snd.integrable_comp_of_integrable H
  have eq:(fun z:ℕ×ℕ=>(f z:ℝ))=fun z=>(z.1:ℝ)+(z.2:ℝ):=by funext z;exact Nat.cast_add ..
  have M:Measurable (fun n:ℕ=>(n:ℝ)):=measurable_of_countable _
  change Integrable _ ((μ.prod μ).map f) ∧ (∫n,(n:ℝ) ∂((μ.prod μ).map f))=_
  constructor
  · apply (integrable_map_measure M.aestronglyMeasurable mf.aemeasurable).mpr
    change Integrable (fun z=>(f z:ℝ)) (μ.prod μ);rw [eq];exact F.add G
  · rw [integral_map mf.aemeasurable M.aestronglyMeasurable,eq,integral_add F G]
    have X:(∫z:ℕ×ℕ,(z.1:ℝ) ∂μ.prod μ)=(∫n,(n:ℝ) ∂μ):=measurePreserving_fst.hasLaw.integral_comp (f:=fun n:ℕ=>(n:ℝ)) M.aestronglyMeasurable
    have Y:(∫z:ℕ×ℕ,(z.2:ℝ) ∂μ.prod μ)=(∫n,(n:ℝ) ∂μ):=measurePreserving_snd.hasLaw.integral_comp (f:=fun n:ℕ=>(n:ℝ)) M.aestronglyMeasurable
    rw [X,Y,two_mul]

theorem leftover_mean_price (M:ℝ)(P:0<M)(k r:ℕ)(hr:r≤1):
    let q:=boltzTilt M P
    let κ:=doubleChargeLaw (packetLaw q k r)
    Integrable (fun n:ℕ=>(n:ℝ)) κ ∧ (∫n,(n:ℝ) ∂κ)≤2*M:=by
  intro q κ
  have H:=packet_mean q k r
  have D:=double_mean _ H.1
  refine ⟨D.1,?_⟩
  rw [D.2,H.2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have point(i:Fin r):(((k+1:ℕ):ℝ)+(i.val:ℝ))*geoMean (geomSuccess q (k+i.val))≤M:=by
    let x:=(((k+i.val:ℕ):ℝ)+1)/M
    have xp:0<x:=by dsimp only [x];positivity
    have hs:geomSuccess q (k+i.val)=expSuccess x xp:=boltzmann_success_as_exp M P _
    rw [hs]
    have B:=mul_le_mul_of_nonneg_left (scaled_geom_mean_le_one x xp).2 P.le
    have z:((k+1:ℕ):ℝ)+(i.val:ℝ)=M*x:=by dsimp only [x];push_cast;field_simp;ring
    rw [z,mul_assoc];simpa only [mul_one] using B
  exact (sum_le_sum (s:=univ) (fun i _=>point i)).trans (by simpa using (mul_le_of_le_one_left P.le (show (r:ℝ)≤1 by exact_mod_cast hr)))

#print axioms padded_double_atom
#print axioms leftover_mean_price
end KiwiLean.R007.BlockFourier
