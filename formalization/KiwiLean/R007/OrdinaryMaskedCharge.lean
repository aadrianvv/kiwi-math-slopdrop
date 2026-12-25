import KiwiLean.R007.ExactEndpointChargeBill
/-! An arbitrary deterministic subset of an endpoint packet, not just
a whole dyadic packet, has the same relative first-moment area bound.
Consequently the true continuum cutoff can be chosen at epsilon·m
without passing to a subsequence of dyadic phases. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Gaussian
open scoped ENNReal NNReal Classical

theorem actual_masked_packet {d:ℕ}(h a:Fin d→ℝ)(hp:∀i,0<h i)
    {ν:Measure (ArrayPair d)} {K:ℝ≥0∞}
    (bill:PacketL2Bill ν ((wing h hp).prod (wing h hp)) K) :
    (∫⁻x,ENNReal.ofReal |amount h a x| ∂ν)≤K*ENNReal.ofReal (sqrt (6*∑i,(a i)^2)):=by
  have E:amount h a=(fun x:ArrayPair d=>∑i:Fin d,(a i*h i)*((x.2 i:ℝ)-(x.1 i:ℝ))):=by
    funext x;simp only [amount,mul_assoc]
  have F:MemLp (amount h a) 2 ((wing h hp).prod (wing h hp)):=by
    rw [E];exact moment_inventory h hp (fun i=>a i*h i)
  exact scalar_packet_bill bill (amount h a) (measurable_of_countable _) F (by positivity) (packet_energy h a hp)

theorem literal_masked_area_bill {n L:ℕ}{M:ℝ}(mp:0<M)(lp:0<L)(keep:Fin n→Bool)
    {ν:Measure (ArrayPair n)}{K:ℝ≥0∞}
    (bill:PacketL2Bill ν ((wing (@temp M L n) (rate_pos mp lp)).prod (wing (@temp M L n) (rate_pos mp lp))) K):
    let B:=fun x:ArrayPair n=>∑i:Fin n, if keep i then (addr L i:ℝ)*((x.2 i:ℝ)-(x.1 i:ℝ)) else 0
    (∫⁻x,ENNReal.ofReal |B x| ∂ν)≤K*ENNReal.ofReal (sqrt (6*M^2*(n:ℝ))):=by
  intro B
  let a:=fun i:Fin n=>if keep i then M else 0
  have E:B=amount (@temp M L n) a:=by
    funext x
    apply sum_congr rfl
    intro i _
    cases h:keep i <;> simp only [a,h,Bool.false_eq_true,ite_false,ite_true,zero_mul,temp]
    field_simp [mp.ne']
  have sq(i:Fin n):a i^2≤M^2:=by
    cases h:keep i <;> simp [a,h,sq_nonneg]
  have E₁:6*∑i:Fin n,(a i)^2≤6*M^2*n:=by
    have H:=sum_le_sum (s:=univ) (fun (i:Fin n) _=>sq i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    linarith only [mul_le_mul_of_nonneg_left H (by norm_num:0≤(6:ℝ)),show (6:ℝ)*(n*M^2)=6*M^2*n by ring]
  rw [E]
  exact (actual_masked_packet (@temp M L n) a (rate_pos mp lp) bill).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt E₁)) _)

/-- Each of the TWO centered early areas of the pinned comparison has its
own square bound: cancelling the sum sheet in the sign statistic does
not justify cancelling it in an area mark. -/
theorem individual_wing_energy {d:ℕ}(h a:Fin d→ℝ)(hp:∀i,0<h i):
    let V:=fun x:Fin d→ℕ=>∑i,a i*(h i*centeredGeo (expSuccess (h i) (hp i)) (x i))
    MemLp V 2 (wing h hp) ∧ (∫x,V x^2 ∂wing h hp)≤3*∑i,(a i)^2:=by
  intro V
  let G:=fun i:Fin d=>geometricMeasure (expSuccess (h i) (hp i))
  let f:=fun (i:Fin d)(z:ℕ)=>a i*(h i*centeredGeo (expSuccess (h i) (hp i)) z)
  have f₂(i:Fin d):MemLp (f i) 2 (G i):=by
    apply MemLp.const_mul
    apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
    simpa only [G,sq_abs] using (true_scaled_moments (h i) (hp i) 2).1
  have P(i:Fin d):MeasurePreserving (fun x:Fin d→ℕ=>x i) (wing h hp) (G i):=measurePreserving_eval G i
  have H (i:Fin d):MemLp (fun x:Fin d→ℕ=>f i (x i)) 2 (wing h hp):=(f₂ i).comp_measurePreserving (P i)
  have V₂:MemLp V 2 (wing h hp):=memLp_finsetSum univ (fun i _=>H i)
  have mean:(∫x,V x ∂wing h hp)=0:=by
    change (∫x,∑i:Fin d,f i (x i) ∂wing h hp)=0
    rw [integral_finsetSum univ (fun i _=>(H i).integrable (by norm_num))]
    apply sum_eq_zero
    intro i _
    change (∫x,(f i ∘ (fun z:Fin d→ℕ=>z i)) x ∂wing h hp)=0
    rw [(P i).hasLaw.integral_comp (f:=f i) (measurable_of_countable _).aestronglyMeasurable]
    simp only [f,G,integral_const_mul,centeredGeo_zero _ (expSuccess_ne _ _),mul_zero]
  have equal(x:ArrayPair d):amount h a x= -(V x.1-V x.2):=by
    simp only [amount,V,←sum_sub_distrib,←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    unfold centeredGeo;ring
  have bound:=packet_energy h a hp
  simp_rw [equal,neg_sq] at bound
  rw [paired_iid_square V₂,variance_of_integral_eq_zero V₂.aemeasurable mean] at bound
  exact ⟨V₂,by linarith only [bound]⟩

#print axioms individual_wing_energy
#print axioms actual_masked_packet
#print axioms literal_masked_area_bill
end KiwiLean.R007.BlockFourier.EndpointPacket
