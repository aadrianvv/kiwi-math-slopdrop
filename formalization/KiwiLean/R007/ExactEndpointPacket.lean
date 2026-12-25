import KiwiLean.R007.FixedSizeArrays
import KiwiLean.R007.AllGeometricMoments
import KiwiLean.R007.GeometricRow
/-! Genuine physical endpoint tails. A remote packet contributes the SAME 
scalar times k to every left cut k below it; every right cut beyond an 
early packet receives exactly the same area increment. The mass-weighted
quadratic bound is computed from the actual independent geometrical wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.EndpointPacket
open ProbabilityTheory MeasureTheory Filter Finset Real
open scoped ENNReal NNReal Classical

def rates {d:ℕ} (h:Fin d→ℝ) (hp:∀i,0<h i) := fun i=>expSuccess (h i) (hp i)
def wing {d:ℕ} (h:Fin d→ℝ) (hp:∀i,0<h i) := blockLaw (rates h hp)
instance {d:ℕ} (h:Fin d→ℝ) (hp:∀i,0<h i) : IsProbabilityMeasure (wing h hp) := by
  unfold wing blockLaw; infer_instance

def amount {d:ℕ} (h a:Fin d→ℝ) (z:ArrayPair d):ℝ :=
  ∑i, a i*(h i*((z.2 i:ℝ)-(z.1 i:ℝ)))

theorem packet_energy {d:ℕ} (h a:Fin d→ℝ) (hp:∀i,0<h i) :
    (∫z,(amount h a z)^2 ∂(wing h hp).prod (wing h hp)) ≤ 6*∑i,(a i)^2 := by
  let p:=rates h hp
  let G:=fun i:Fin d=>geometricMeasure (p i)
  let f:=fun (i:Fin d)(n:ℕ)=> h i*centeredGeo (p i) n
  let g:=fun (i:Fin d)(n:ℕ)=>a i*f i n
  let V:=fun x:Fin d→ℕ=>∑i, g i (x i)
  have f₂(i:Fin d):MemLp (f i) 2 (G i):=by
    apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
    simpa only [f,G,p,rates,sq_abs] using (true_scaled_moments (h i) (hp i) 2).1
  have g₂ (i:Fin d):MemLp (g i) 2 (G i):=(f₂ i).const_mul _
  have fv (i:Fin d):variance (f i) (G i)≤3:=by
    rw [variance_eq_sub (f₂ i)]
    have I:(∫x,(f i x)^2 ∂G i)≤(3:ℝ):=by
      simpa only [f,G,p,rates,sq_abs,Nat.factorial_two,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using (true_scaled_moments (h i) (hp i) 2).2
    exact (sub_le_self _ (sq_nonneg _)).trans I
  have V₂:MemLp V 2 (wing h hp):=memLp_finsetSum univ fun i _=>(g₂ i).comp_measurePreserving (measurePreserving_eval G i)
  have E:V=∑i:Fin d, fun x:Fin d→ℕ=>g i (x i) :=by funext x;simp [V]
  have var:variance V (wing h hp)≤∑i,3*(a i)^2:=by
    rw [E,wing,blockLaw,variance_sum_pi (μ:=G) (X:=g) g₂]
    apply sum_le_sum;intro i _
    change variance (fun x=>a i*f i x) (G i)≤_
    rw [variance_const_mul]
    exact (mul_le_mul_of_nonneg_left (fv i) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have A(z:ArrayPair d):amount h a z= -(V z.1-V z.2):=by
    simp only [amount,V,←sum_sub_distrib,←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    dsimp [g,f,centeredGeo]; ring
  simp_rw [A,neg_sq]
  rw [paired_iid_square V₂]
  exact (mul_le_mul_of_nonneg_left var (by norm_num:0≤(2:ℝ))).trans_eq (by rw [←mul_sum];ring)

def addr (L:ℕ) {n:ℕ} (i:Fin n):ℕ:=L+i.val
def temp (M:ℝ) (L:ℕ) {n:ℕ} (i:Fin n):ℝ:=(addr L i:ℝ)/M
def rawPart (L:ℕ) {n:ℕ} (k:ℕ) (z:ArrayPair n):ℝ :=
  ∑i,((min k (addr L i):ℕ):ℝ)*((z.2 i:ℝ)-(z.1 i:ℝ))
def countPart {n:ℕ} (z:ArrayPair n):ℝ := ∑i,((z.2 i:ℝ)-(z.1 i:ℝ))
def areaPart (L:ℕ) {n:ℕ} (z:ArrayPair n):ℝ :=
  ∑i,(addr L i:ℝ)*((z.2 i:ℝ)-(z.1 i:ℝ))

theorem left_exact (L:ℕ) {n k:ℕ} (hk:k≤L) (z:ArrayPair n):rawPart L k z=(k:ℝ)*countPart z:= by
  simp only [rawPart,countPart,mul_sum]
  apply sum_congr rfl;intro i _
  rw [min_eq_left (show k≤addr L i from hk.trans (Nat.le_add_right ..))]
theorem right_exact (L:ℕ) {n k:ℕ} (hk:L+n≤k) (z:ArrayPair n):rawPart L k z=areaPart L z:= by
  unfold rawPart areaPart
  apply sum_congr rfl;intro i _
  rw [min_eq_right (show addr L i≤k from (Nat.add_le_add_left i.isLt.le L).trans hk)]

theorem rate_pos {M:ℝ} (p:0<M) {L n:ℕ} (lp:0<L) (i:Fin n):0<temp M L i:= by
  unfold temp;exact div_pos (by exact_mod_cast lp.trans_le (Nat.le_add_right L i.val)) p

theorem outer_packet_energy {M:ℝ} (p:0<M) {L n:ℕ} (lp:0<L)
    (nl:n≤L) :
    let μ:=wing (@temp M L n) (rate_pos p lp)
    (∫z,(countPart z)^2 ∂μ.prod μ)≤ 6*M^2/(L:ℝ) ∧
    (∫z,(areaPart L z)^2 ∂μ.prod μ)≤ 6*M^2*n :=by
  intro μ
  have P:0<(L:ℝ):=by exact_mod_cast lp
  let a:=fun i:Fin n=>M/(addr L i:ℝ)
  have A(z:ArrayPair n):amount (temp M L) a z =countPart z:=by
    apply sum_congr rfl;intro i _
    have V:0<(addr L i:ℝ):=by exact_mod_cast lp.trans_le (Nat.le_add_right L i.val)
    dsimp [a,temp]; field_simp
  have B(z:ArrayPair n):amount (temp M L) (fun _=>M) z=areaPart L z:=by
    apply sum_congr rfl;intro i _
    dsimp [temp];field_simp
  constructor
  · have H:=packet_energy (temp M L) a (rate_pos p lp)
    simp_rw [A] at H
    apply H.trans
    have H₀:∑i,(a i)^2 ≤ (n:ℝ)*(M/L)^2:=by
      apply (sum_le_sum (fun (i:Fin n) _=>pow_le_pow_left₀ (by positivity : 0 ≤ M/(addr L i:ℝ)) 
        (div_le_div_of_nonneg_left p.le P (by exact_mod_cast Nat.le_add_right L i.val)) 2)).trans_eq
      simp
    calc _ ≤ 6*((L:ℝ)*(M/L)^2) := mul_le_mul_of_nonneg_left (H₀.trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast nl) (sq_nonneg _))) (by norm_num)
         _ = _ :=by field_simp
  · have H:=packet_energy (d:=n) (temp M L) (fun _=>M) (rate_pos p lp)
    simp_rw [B] at H
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ),mul_assoc] using H

#print axioms outer_packet_energy
end KiwiLean.R007.BlockFourier.EndpointPacket
