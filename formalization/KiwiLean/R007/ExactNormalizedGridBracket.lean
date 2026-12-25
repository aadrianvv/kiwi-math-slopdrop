import KiwiLean.R007.ExactFullGridTwoPins
import KiwiLean.R007.ExactCentralActualFees
/-! Multiplicative size normalization preserves the mesh comparison:
the loss for missing an unobserved INTEGER cut is O(mesh width)
even after multiplying by BOTH natural lattice-atom scales. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def gridBill (a B ε C D h:ℝ):ℝ:=(reserveConstant C/(h*sqrt h))*(reserveConstant D/(h*sqrt h))*
  (4*B^2/((1-exp (-a))^2*ε^2))
theorem normalized_true_grid_lower {i:Type*}{M a η B ε ξ r h:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(hp:0<h)(et:0≤η)(C D:ℝ)
    (L N K w v n J m:ℕ)(lp:0<L)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(hn:h*M≤(N:ℝ))(hk:h*M≤(K:ℝ))
    (small:(m:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(dy:((2*N+w:ℕ):ℝ)≤B*M)(dz:((2*K+v:ℕ):ℝ)≤B*M)
    (x y:ArrayPair L)(t:i→ℝ)(mesh:CutMesh M ξ L (min (L+(2*N+w)) (L+(2*K+v))) J m t)
    (rn:0≤r)(fee:2*ε+ξ*|sideOffset (boltzTilt M mp) L (2*N+w) (2*K+v)/sqrt M|≤r)
    (fee':2*ε+ξ*|sideOffset (boltzTilt M mp) L (2*K+v) (2*N+w)/sqrt M|≤r):
    let q:=boltzTilt M mp;let μ:=(tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))
    let S:=(@lateFiber L (2*N+w) n x)×ˢ(@lateFiber L (2*K+v) n y)
    (M*sqrt M)^2*μ.real (S∩{z|twoTrueGrid M q lp x y z.1 z.2 t r})≤
        (M*sqrt M)^2*μ.real (late5Event n L (earlyFive lp x y))+η*gridBill a B ε C D h:=by
  intro q μ S
  let scale:=M*sqrt M
  have sp:0≤scale:=mul_nonneg mp.le (sqrt_nonneg M)
  let A:=late5Event (u:=2*N+w) (v:=2*K+v) n L (earlyFive lp x y)
  let E:=S∩{z|twoTrueGrid M q lp x y z.1 z.2 t r}
  let frac:=η*B^2/((1-exp (-a))^2*ε^2)
  have f0:0≤frac:=by dsimp only[frac];positivity
  let bfee:=(atomFee C N*atomFee D K)*(4*ENNReal.ofReal frac)
  have top:bfee≠⊤:=by dsimp only[bfee,atomFee];finiteness
  have H:=((priced_true_grid mp ap ep C D L N K w v n J m lp Np Kp cut eN eK small time dy dz x y t mesh rn fee fee').1)
  change μ E≤μ A+bfee at H
  have R:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A,top⟩) H
  rw [ENNReal.toReal_add (measure_ne_top μ A) top] at R
  change μ.real E≤μ.real A+bfee.toReal at R
  change scale^2*μ.real E≤scale^2*μ.real A+_
  apply (mul_le_mul_of_nonneg_left R (sq_nonneg scale)).trans
  rw[mul_add]
  apply add_le_add le_rfl
  have X:=true_fee mp hp C N hn;have Y:=true_fee mp hp D K hk
  let c:=reserveConstant C/(h*sqrt h);let d:=reserveConstant D/(h*sqrt h)
  have cp:0≤c:=div_nonneg (reserveConstant_pos C).le (mul_nonneg hp.le (sqrt_nonneg _))
  have second:0≤scale*(atomFee D K).toReal:=mul_nonneg sp ENNReal.toReal_nonneg
  have U:=mul_le_mul_of_nonneg_right (mul_le_mul X Y second cp) (mul_nonneg (by norm_num:0≤(4:ℝ)) f0)
  rw [show bfee.toReal=((atomFee C N).toReal*(atomFee D K).toReal)*(4*frac) by
    simp [bfee,ENNReal.toReal_ofReal f0]]
  calc scale^2*((atomFee C N).toReal*(atomFee D K).toReal*(4*frac))=
       (scale*(atomFee C N).toReal)*(scale*(atomFee D K).toReal)*(4*frac):=by ring
       _≤c*d*(4*frac):=U
       _=η*gridBill a B ε C D h:=by dsimp only[c,d,frac,gridBill];ring
#print axioms normalized_true_grid_lower
end KiwiLean.R007.BlockFourier.MacroBridge
