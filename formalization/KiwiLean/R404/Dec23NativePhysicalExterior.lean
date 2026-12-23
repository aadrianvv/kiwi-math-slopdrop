import KiwiLean.R404.Dec23ReferenceFirstSlope
import KiwiLean.R404.Dec23LeadingExteriorInterpolation
import KiwiLean.R404.TriangularClippedTail

/-! The leading, all-H outside power for the actual cluster probabilities.
No area-measure limit, reference Fourier estimates for every shell or
derivative profile is used. Interpolating a *finite* tail and the first
point-difference gives the exact power of a single lattice spacing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def rawTiltCoordinate (n:ℕ) (p:Icc (0:ℝ) 1):ℝ:=((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)
def rawWeightedAtom (n:ℕ) (p:Icc (0:ℝ) 1):ℝ:=(n:ℝ)^(96/91:ℝ)*fullVolumeMass p n
def RawPhysicalExteriorPowers : Prop :=
  ∀H:ℝ,0≤H→∃C:ℝ,0≤C ∧ ∀n:ℕ,2≤n→∀p:Icc (0:ℝ) 1,1≤|rawTiltCoordinate n p|→
         |rawWeightedAtom n p|≤C*(1+|rawTiltCoordinate n p|)^(-H)


private theorem leading_reference_ratio (p:Icc (0:ℝ) 1) (pc:(p:ℝ)≠1/2) (n:ℕ):
    |rawTiltCoordinate n p|=((n:ℝ)/(referenceRadius p)^volumeExponent)^(36/91:ℝ):=by
  have hp:0 < |(p:ℝ)-1/2|:=abs_pos.mpr (sub_ne_zero.mpr pc)
  have T0:0≤referenceRadius p:=zero_le_one.trans (referenceRadius_ge_one p pc)
  rw [rawTiltCoordinate,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg T0 _),
    ←Real.rpow_mul T0,show volumeExponent*(36/91:ℝ)=3/4 by norm_num [volumeExponent],referenceRadius,
    ←Real.rpow_mul hp.le,show (-(4/3:ℝ))*(3/4:ℝ)= -1 by norm_num,Real.rpow_neg_one,div_inv_eq_mul,mul_comm]

theorem native_exterior_of_rectangle_and_first (rect:ReferenceRectangleInputs) (upper:UniformLocalUpper 1 1 1):
    RawPhysicalExteriorPowers:=by
  obtain ⟨K,C,c,K0,C0,cp,rad⟩:=reference_tails_of_rectangle rect
  obtain ⟨D,D0,slope⟩:=reference_slope_of_first upper
  intro H H0
  let ρ:ℝ:=96/91
  let σ:ℝ:=36/91
  let k:=⌈ρ+σ*H⌉₊+1
  let m:=4*k
  have mp:0<m:=by dsimp only [m,k];omega
  have kval:ρ+σ*H≤(k:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈ρ+σ*H⌉₊)
  let A:=C*((2*m).factorial:ℝ)/c^(2*m)+
    ((volumeArmConstant K*(2:ℝ)^armExponent)^(m+1)*(m:ℝ)^(m+1)*72^m)
  have va:0≤volumeArmConstant K:=zero_le_one.trans (volumeArmConstant_ge_one K)
  have A0:0≤A:=by dsimp only [A];positivity
  let X:=1+2*D*A
  have Xp:0<X:=by dsimp only [X];positivity
  refine ⟨X*(2:ℝ)^H,mul_nonneg Xp.le (Real.rpow_nonneg (by norm_num) _),?_⟩
  intro n np p out
  have nn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have pc:(p:ℝ)≠1/2:=by
    intro eq
    simp only [rawTiltCoordinate,eq,sub_self,zero_mul,abs_zero] at out
    exact (by norm_num : ¬(1:ℝ)≤0) out
  let T:=referenceRadius p
  let M:=T^volumeExponent
  let P:=T^(-armExponent)
  let y:ℝ:=(n:ℝ)/M
  have T1:1≤T:=referenceRadius_ge_one p pc
  have Tp:0<T:=zero_lt_one.trans_le T1
  have Mp:0<M:=Real.rpow_pos_of_pos Tp _
  have Pp:0<P:=Real.rpow_pos_of_pos Tp _
  have y0:0<y:=div_pos nn Mp
  have ratio:|rawTiltCoordinate n p|=y^σ:=leading_reference_ratio p pc n
  have y1:1≤y:=by
    by_contra! h
    exact (not_lt_of_ge out) (ratio ▸ Real.rpow_lt_one y0.le h (by norm_num [σ]))
  have vol:M≤(n:ℝ):=by simpa only [one_mul] using (le_div_iff₀ Mp).mp y1
  have eq:((m:ℝ)/2)=(2*k:ℕ):=by dsimp only [m];push_cast;ring
  have tail:finiteClusterVolumeTail p n≤A*P*(M/(n:ℝ))^(2*k):=by
    have r:=rad p pc
    simpa only [finiteClusterVolumeTail,eq,Real.rpow_natCast] using finiteVolume_tail_le_clipped_power p T1 K0 C0 cp mp vol r.arm r.outer
  have atom:=leading_atom_from_slope_tail p Pp.le Mp D0 A0
    (fun j hj=>slope p pc j (vol.trans (by exact_mod_cast hj))) tail
  have PM:P/M=M^(-ρ):=by
    dsimp only [P,M,ρ];rw [←Real.rpow_sub Tp,←Real.rpow_mul Tp.le]
    congr 1;norm_num [volumeExponent,armExponent]
  have inv:M/(n:ℝ)=y⁻¹:=by dsimp only [y];rw [inv_div]
  have e:(n:ℝ)^ρ*(P/M)*(M/(n:ℝ))^k=y^(ρ-(k:ℝ)):=by
    rw [PM,Real.rpow_neg Mp.le,←div_eq_mul_inv,←Real.div_rpow nn.le Mp.le,inv,inv_pow,Real.rpow_sub y0,Real.rpow_natCast]
    exact (div_eq_mul_inv ..).symm
  have point:|rawWeightedAtom n p|≤X*|rawTiltCoordinate n p|^(-H):=by
    rw [ratio,←Real.rpow_mul y0.le,rawWeightedAtom,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg nn.le (96/91:ℝ)) (show (0:ℝ)≤fullVolumeMass p n from measureReal_nonneg))]
    change (n:ℝ)^ρ*fullVolumeMass p n≤_
    calc _ ≤ (n:ℝ)^ρ*(X*(P/M)*(M/(n:ℝ))^k):=mul_le_mul_of_nonneg_left atom (Real.rpow_nonneg nn.le _)
         _ = X*((n:ℝ)^ρ*(P/M)*(M/(n:ℝ))^k):=by ring
         _ ≤ _:=by rw [e];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le y1 (by linarith only [kval])) Xp.le
  let w:=|rawTiltCoordinate n p|
  have wp:0<w:=zero_lt_one.trans_le out
  have shave:w^(-H)≤(2:ℝ)^H*(1+w)^(-H):=by
    have E:(2:ℝ)^H*((2:ℝ)*w)^(-H)=w^(-H):=by
      rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) wp.le,←mul_assoc,←Real.rpow_add (by norm_num:(0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul]
    rw [←E]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [out] : 1+w≤2*w) (neg_nonpos.mpr H0)) (by positivity)
  exact point.trans ((mul_le_mul_of_nonneg_left shave Xp.le).trans_eq (mul_assoc _ _ _).symm)

#print axioms native_exterior_of_rectangle_and_first
end KiwiLean.R404.Triangular.RecordCross
end
