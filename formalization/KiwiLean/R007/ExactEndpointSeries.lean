import KiwiLean.R007.ExactEndpointChargeBill
import KiwiLean.R007.DyadicEndpointBudget
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
/-! Remove a whole family of endpoint packets after a rare wall. No
independence between different packets is used. On the left the raw
omission divided by k is a SINGLE signed scalar for all k; on the
right the omitted raw area is itself a SINGLE scalar. Thus Markov
bounds are simultaneous over all k with no cardinality multiplier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Gaussian
open scoped ENNReal NNReal Classical

theorem finite_bill {S:Type*} [MeasurableSpace S] (ν:Measure S) (m:ℕ)
    (F:Fin m→S→ℝ) (fm:∀i,Measurable (F i)) (b:Fin m→ℝ) (bn:∀i,0≤b i)
    (K:ℝ≥0∞) (cost:∀i,(∫⁻x,ENNReal.ofReal |F i x| ∂ν)≤K*ENNReal.ofReal (b i)) (t:ℝ):
    ENNReal.ofReal t*ν {x|t≤|∑i,F i x|} ≤ K*ENNReal.ofReal (∑i,b i):=by
  let G:=fun x:S=>∑i,ENNReal.ofReal |F i x|
  have gm:Measurable G:=Finset.measurable_fun_sum _ fun i _=>ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (fm i))
  have sub:{x:S|t≤|∑i,F i x|}⊆ {x:S|ENNReal.ofReal t≤G x}:=by
    intro x h
    change ENNReal.ofReal t≤∑i,ENNReal.ofReal |F i x|
    rw[←ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h.trans (abs_sum_le_sum_abs _ _))
  apply (mul_le_mul_right (measure_mono sub) _).trans ((mul_meas_ge_le_lintegral gm _).trans ?_)
  rw[show (∫⁻x,G x ∂ν)=∑i,∫⁻x,ENNReal.ofReal |F i x| ∂ν from lintegral_finsetSum _ (fun i _=>ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (fm i)))]
  exact (sum_le_sum (fun i _=>cost i)).trans_eq (by rw [←mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _=>bn i)])

theorem aggregate_true_packets {S:Type*} [MeasurableSpace S] (ν:Measure S) (m:ℕ) (n L:Fin m→ℕ)
    {M:ℝ}(mp:0<M)(lp:∀i,0<L i)(nl:∀i,n i≤L i)
    (out:(i:Fin m)→S→ArrayPair (n i)) (om:∀i,Measurable (out i)) (K:ℝ≥0∞)
    (bill:∀i,PacketL2Bill (ν.map (out i))
      ((wing (@temp M (L i) (n i)) (rate_pos mp (lp i))).prod (wing (@temp M (L i) (n i)) (rate_pos mp (lp i)))) K)
    (t:ℝ):
    let H:=fun k x=>∑i,rawPart (L i) k (out i x)
    ENNReal.ofReal t*ν {x|∃k:ℕ,0<k ∧ (∀i,k≤L i) ∧ t*k≤|H k x|} ≤ K*ENNReal.ofReal (∑i,√(6*M^2/(L i:ℝ))) ∧
    ENNReal.ofReal t*ν {x|∃k:ℕ,(∀i,L i+n i≤k) ∧ t≤|H k x|} ≤ K*ENNReal.ofReal (∑i,√(6*M^2*(n i:ℝ))) :=by
  intro H
  have B(i:Fin m):=(actual_endpoint_charges (bill i) mp (lp i) (nl i) id (MeasurePreserving.id _))
  have f(i:Fin m):Measurable (fun x=>countPart (out i x)) := (measurable_of_countable (countPart:ArrayPair (n i)→ℝ)).comp (om i)
  have g(i:Fin m):Measurable (fun x=>areaPart (L i) (out i x)) := (measurable_of_countable (areaPart (L i):ArrayPair (n i)→ℝ)).comp (om i)
  have mapF (i:Fin m)(a:ArrayPair (n i)→ℝ):
    (∫⁻z,ENNReal.ofReal |a z| ∂ν.map (out i))=∫⁻x,ENNReal.ofReal |a (out i x)| ∂ν :=
    lintegral_map ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_of_countable a)))) (om i)
  have B1 (i:Fin m):(∫⁻x,ENNReal.ofReal |countPart (out i x)| ∂ν)≤K*ENNReal.ofReal (√(6*M^2/(L i:ℝ))):=by
    rw [←mapF i];exact (B i).1
  have B2 (i:Fin m):(∫⁻x,ENNReal.ofReal |areaPart (L i) (out i x)| ∂ν)≤K*ENNReal.ofReal (√(6*M^2*(n i:ℝ))):=by
    rw [←mapF i];exact (B i).2
  constructor
  · apply (mul_le_mul_right (measure_mono ?_) _).trans (finite_bill ν m _ f _ (fun _=>sqrt_nonneg _) K B1 t)
    rintro x ⟨k,kp,b,z⟩
    have Q:H k x=(k:ℝ)*∑i,countPart (out i x):=by
      unfold H;rw[mul_sum];apply sum_congr rfl;intro i _; exact left_exact _ (b i) _
    rw[Q,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),mul_comm t] at z
    exact le_of_mul_le_mul_left z (by exact_mod_cast kp)
  · apply (mul_le_mul_right (measure_mono ?_) _).trans (finite_bill ν m _ g _ (fun _=>sqrt_nonneg _) K B2 t)
    rintro x ⟨k,b,z⟩
    have Q:H k x=∑i,areaPart (L i) (out i x):=by
      apply sum_congr rfl;intro i _;exact right_exact _ (b i) _
    change t≤|∑i,areaPart (L i) (out i x)|
    simpa only [Q] using z

#print axioms aggregate_true_packets
end KiwiLean.R007.BlockFourier.EndpointPacket

