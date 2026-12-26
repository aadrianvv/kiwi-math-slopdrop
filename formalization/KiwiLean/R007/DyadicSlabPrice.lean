import KiwiLean.R007.DyadicArrayScales
import KiwiLean.R007.PhysicalGroupHighMoments
/-! Close the dyadic powers in the strong approximation. All
constants are independent of temperature, starting cell and block length.
Any fixed positive saving suffices in the interior/endpoint transfer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier

def slabV:ℝ:=2^47*((exp 1)^2*transportConstant)
def slabB (p:ℕ):ℝ:=residualConst p*((2:ℝ)^24)^p
def slabC (p:ℕ):ℝ:=2^p*((2:ℝ)^48*exp (2^p*2^48*(slabV+slabB p))+
  (2:ℝ)^48*(2^47+1)*slabB p)
theorem transport_nonneg:0≤transportConstant:=by
  have E:0≤∫z:ℝ,z^4 ∂gaussianReal 0 1:=integral_nonneg (fun _=>by positivity)
  have D:0≤decayConstant:=by unfold decayConstant;positivity [cubicConstant_pos]
  unfold transportConstant fourthConstant;positivity
theorem slabV_nonneg:0≤slabV:=by unfold slabV;positivity [transport_nonneg]
theorem slabB_nonneg (p:ℕ):0≤slabB p:=by
  have G:0≤normalMoment p:=integral_nonneg (fun _=>by positivity)
  unfold slabB residualConst prefixMomentConstant;positivity

theorem slab_price_inputs (j p:ℕ):
    let l:ℝ:=chunkLength j;let m:ℝ:=chunkCount j;let K:ℝ:=costMesh j
    m≤2^48*K^48 ∧ l*(exp 1)^2*transportConstant/K^2≤slabV*K^46 ∧
       residualConst p*(sqrt l)^p≤slabB p*K^(24*p):=by
  intro l m K
  have S:=true_dyadic_shapes j
  have kp:0<K:=by dsimp only [K];exact_mod_cast S.2.1
  have lb:l≤2^47*K^48:=by dsimp only [l,K];exact_mod_cast S.2.2.2.1
  have mb:m≤2^48*K^48:=by dsimp only [m,K];exact_mod_cast S.2.2.2.2.1
  have R:0≤residualConst p:=by
    have G:0≤normalMoment p:=integral_nonneg (fun _=>by positivity)
    unfold residualConst prefixMomentConstant;positivity
  have root:sqrt l≤2^24*K^24:=by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply lb.trans
    have e:(2:ℝ)^47≤2^48:=by norm_num
    calc _≤(2:ℝ)^48*K^48:=mul_le_mul_of_nonneg_right e (pow_nonneg kp.le _)
         _=((2:ℝ)^24*K^24)^2:=by rw [mul_pow,←pow_mul,←pow_mul]
  refine ⟨mb,?_,?_⟩
  · apply (div_le_iff₀ (sq_pos_of_pos kp)).mpr
    have c:0≤(exp 1)^2*transportConstant:=mul_nonneg (sq_nonneg _) transport_nonneg
    calc l*(exp 1)^2*transportConstant=l*((exp 1)^2*transportConstant):=by ring
         _≤(2^47*K^48)*((exp 1)^2*transportConstant):=mul_le_mul_of_nonneg_right lb c
         _=(slabV*K^46)*K^2:=by unfold slabV;ring
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) root p) R).trans_eq
      (by rw [mul_pow,←pow_mul K];unfold slabB;exact (mul_assoc _ _ _).symm)

theorem slab_max_price (j p:ℕ)(large:96≤p):
    let l:ℝ:=chunkLength j;let m:ℝ:=chunkCount j;let K:ℝ:=costMesh j
    2^p*(m*((K^47)^p*exp (2^p*2^48*(slabV+slabB p)))+
      m*(l+1)*(residualConst p*(sqrt l)^p)) ≤
      slabC p*((fullLength j:ℝ)^((1/2:ℝ)-1/192))^p:=by
  intro l m K
  let a:ℝ:=2^48;let b:ℝ:=2^47;let B:=slabB p
  let E:=exp (2^p*2^48*(slabV+B))
  let r:=K^47*√K
  have shape:=true_dyadic_shapes j
  have K1:1≤K:=by dsimp only [K];exact_mod_cast shape.2.1
  have K0:0≤K:=zero_le_one.trans K1
  have Kp:1≤K^48:=one_le_pow₀ K1
  have sb:=slab_price_inputs j p
  have mb:m≤a*K^48:=sb.1
  have lb:l≤b*K^48:=by dsimp only [l,b,K];exact_mod_cast shape.2.2.2.1
  have L1:l+1≤(b+1)*K^48:=by rw [add_mul,one_mul];exact add_le_add lb Kp
  have M0:0≤m:=Nat.cast_nonneg _
  have L0:0≤l:=Nat.cast_nonneg _
  have B0:0≤B:=slabB_nonneg p
  have ab0:0≤a*(b+1)*B:=by dsimp only [a,b];positivity
  have Er:0≤E:=Real.exp_nonneg _
  have rp:0≤r:=mul_nonneg (pow_nonneg K0 _) (Real.sqrt_nonneg _)
  have half:1≤√K:=(Real.le_sqrt (by norm_num) K0).mpr (by simpa only [one_pow] using K1)
  have Lb:m*((K^47)^p*E)≤a*E*r^p:=by
    calc _≤(a*K^48)*((K^47)^p*E):=mul_le_mul_of_nonneg_right mb (by positivity)
         _=(a*E)*(K^48*(K^47)^p):=by ring
         _≤_:=mul_le_mul_of_nonneg_left (dyadic_absorb_boundary K K1 p large) (mul_nonneg (by dsimp [a];positivity) Er)
  have Rb:m*(l+1)*(residualConst p*(sqrt l)^p)≤a*(b+1)*B*r^p:=by
    have H:m*(l+1)≤(a*K^48)*((b+1)*K^48):=mul_le_mul mb L1 (by positivity) (M0.trans mb)
    have G:=mul_le_mul H sb.2.2 (by
      have N:0≤residualConst p:=by
        have NN:0≤normalMoment p:=integral_nonneg (fun _=>by positivity)
        unfold residualConst prefixMomentConstant;positivity
      positivity) (by dsimp only [a,b];positivity)
    have E1:K^(96+24*p)≤r^p:=by
      calc _≤K^(47*p):=pow_le_pow_right₀ K1 (by omega)
           _=(K^47)^p:=pow_mul _ _ _
           _≤r^p:=pow_le_pow_left₀ (pow_nonneg K0 _) (le_mul_of_one_le_right (pow_nonneg K0 _) half) _
    apply G.trans
    calc (a*K^48)*((b+1)*K^48)*(slabB p*K^(24*p))=(a*(b+1)*B)*K^(96+24*p):=by
           rw [pow_add];dsimp only [B];ring
         _≤_:=mul_le_mul_of_nonneg_left E1 ab0
  have ps:=pow_le_pow_left₀ rp (dyadic_power_saving j) p
  calc _≤2^p*((a*E)*r^p+(a*(b+1)*B)*r^p):=mul_le_mul_of_nonneg_left (add_le_add Lb Rb) (by positivity)
       _=slabC p*r^p:=by unfold slabC;dsimp only [a,b,E,B];ring
       _≤_:=mul_le_mul_of_nonneg_left ps (by unfold slabC;positivity [slabB_nonneg p])
#print axioms slab_max_price
end KiwiLean.R007.BlockApprox
