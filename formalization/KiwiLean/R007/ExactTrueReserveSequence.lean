import KiwiLean.R007.ExactMacroReserveSD
import KiwiLean.R007.TwoGeometricBridgeWeight
import KiwiLean.R007.ExactLatticeWeakPair
/-! Install a macroscopic reserve directly into the actual Gibbs
lattice at any fixed real point and positive width. Retain all
consecutive weights; odd/even side lengths do not affect its span. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

def startAt (a M:ℝ):ℕ:=⌊a*M⌋₊
def halfWidth (h M:ℝ):ℕ:=⌊h*M⌋₊+1

theorem concrete_reserve_limits {a h:ℝ}(ap:0<a)(hp:0<h)(M:ℕ→ℝ)(large:Tendsto M atTop atTop):
   Tendsto (fun n=>halfWidth h (M n)) atTop atTop ∧
   Tendsto (fun n=>knot (M n) (startAt a (M n)) 0) atTop (𝓝 a) ∧
   Tendsto (fun n=>knot (M n) (startAt a (M n)) (2*halfWidth h (M n))) atTop (𝓝 (a+2*h)):=by
  have H:=PartitionSmooth.width_to_scale hp M large
  have A:=PartitionSmooth.width_to_scale ap M large
  have O:Tendsto (fun n=>1/M n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop large
  have NF:=tendsto_nat_floor_atTop.comp (large.const_mul_atTop hp)
  have N:Tendsto (fun n=>(halfWidth h (M n):ℝ)/M n) atTop (𝓝 h):=by
    have G:=H.add O;rw [add_zero] at G
    exact G.congr (fun n=>by simp only[halfWidth,Nat.cast_add,Nat.cast_one,add_div])
  refine ⟨tendsto_atTop_mono (fun n=>Nat.le_succ _) NF,?_,?_⟩
  · simpa only[knot,startAt,Nat.cast_zero,add_zero] using A
  · refine (A.add (N.const_mul 2)).congr (fun n=>?_);unfold knot startAt;push_cast;ring

theorem concrete_bounds {a h M:ℝ}(ap:0<a)(hp:0<h)(one:1≤M)
    (i:Fin (2*halfWidth h M)):
    let x:=knot M (startAt a M) (i.val+1)
    a≤x ∧ x≤a+2*h+2 ∧ a/(h+1)≤scaleWeights (halfWidth h M) (startAt a M+1) i ∧
       scaleWeights (halfWidth h M) (startAt a M+1) i≤(a+2*h+2)/h:=by
  intro x
  have mp:=zero_lt_one.trans_le one
  let C:=a+2*h+2
  have cap:0<C:=by dsimp[C];positivity
  let S:=startAt a M
  let N:=halfWidth h M
  have nf:(N:ℝ)=⌊h*M⌋₊+1:=by simp [N,halfWidth]
  have sp:(S:ℝ)≤a*M:=Nat.floor_le (mul_nonneg ap.le mp.le)
  have sp':a*M<(S:ℝ)+1:=Nat.lt_floor_add_one _
  have nw:(N:ℝ)≤(h+1)*M:=by rw[nf];nlinarith only[Nat.floor_le (mul_nonneg hp.le mp.le),one]
  have nw':h*M≤(N:ℝ):=by rw[nf];exact (Nat.lt_floor_add_one _).le
  have np:0<(N:ℝ):= (mul_pos hp mp).trans_le nw'
  have I:(i.val:ℝ)+1≤2*(N:ℝ):=by exact_mod_cast i.isLt
  have I0:0≤(i.val:ℝ):=Nat.cast_nonneg _
  let Y:ℝ:=(S:ℝ)+i.val+1
  have yl:a*M≤Y:=by dsimp[Y];linarith
  have yu:Y≤C*M:=by dsimp[Y,C];nlinarith only[sp,I,nw]
  have eq:x=Y/M:=by dsimp[x,Y,knot,S];push_cast;ring
  have eq':scaleWeights (halfWidth h M) (startAt a M+1) i=Y/(N:ℝ):=by
    dsimp[scaleWeights,Y,N,S];push_cast;ring
  rw [eq,eq']
  refine ⟨(le_div_iff₀ mp).mpr yl,(div_le_iff₀ mp).mpr yu,?_,?_⟩
  · apply (div_le_div_iff₀ (by positivity:0<h+1) np).mpr
    calc a*(N:ℝ)≤a*((h+1)*M):=mul_le_mul_of_nonneg_left nw ap.le
         _=(a*M)*(h+1):=by ring
         _≤Y*(h+1):=mul_le_mul_of_nonneg_right yl (by positivity)
  · apply (div_le_div_iff₀ np hp).mpr
    calc Y*h≤(C*M)*h:=mul_le_mul_of_nonneg_right yu hp.le
         _=C*(h*M):=by ring
         _≤C*(N:ℝ):=mul_le_mul_of_nonneg_left nw' cap.le

def physicalReserve {a h:ℝ}(ap:0<a)(hp:0<h)(M:ℕ→ℝ)(one:∀n,1≤M n)
    (large:Tendsto M atTop atTop)(D:ℕ→ℕ):ReserveSequence where
  N:=fun n=>halfWidth h (M n)
  b:=fun n=>startAt a (M n)+1
  target:=D
  p:=fun n=>rawRates (M n) (zero_lt_one.trans_le (one n)) (startAt a (M n))
  hN:=fun n=>Nat.le_add_left _ _
  hdiv:=(concrete_reserve_limits ap hp M large).1
  δ:=1-exp (-a)
  ρ:=exp (-(a+2*h+2))
  a:=a/(h+1)
  B:=(a+2*h+2)/h
  hδ:=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ap))
  hρ:=exp_pos _
  ha:=by positivity
  hB:=by positivity
  hp:=by
    intro n i;have J:=(concrete_bounds ap hp (one n) i).1
    rw [rawRates,boltzmann_success_as_exp]
    change 1-exp (-a)≤1-exp (-((((startAt a (M n)+i.val:ℕ):ℝ)+1)/M n))
    apply sub_le_sub_left;apply exp_le_exp.mpr;apply neg_le_neg;unfold knot at J
    push_cast at J ⊢;simpa only[add_assoc] using J
  hr:=by
    intro n i;have J:=(concrete_bounds ap hp (one n) i).2.1
    rw [rawRates,boltzmann_success_as_exp]
    change exp (-(a+2*h+2))≤1-(1-exp (-((((startAt a (M n)+i.val:ℕ):ℝ)+1)/M n)))
    rw[sub_sub_cancel];apply exp_le_exp.mpr;apply neg_le_neg;unfold knot at J
    push_cast at J ⊢;simpa only[add_assoc] using J
  hw:=fun n i=>(concrete_bounds ap hp (one n) i).2.2.1
  hW:=fun n i=>(concrete_bounds ap hp (one n) i).2.2.2

theorem concrete_reserve_sd {a h:ℝ}(ap:0<a)(hp:0<h)(M:ℕ→ℝ)(one:∀n,1≤M n)
    (large:Tendsto M atTop atTop)(D:ℕ→ℕ):
    0<areaSD a (a+2*h) ∧ Tendsto (fun n=>(physicalReserve ap hp M one large D).sd n/(M n*sqrt (M n)))
       atTop (𝓝 (areaSD a (a+2*h))):=by
  obtain ⟨_,A,B⟩:=concrete_reserve_limits ap hp M large
  refine ⟨area_sd_positive ap (by linarith),?_⟩
  apply physical_reserve_sd ap (by linarith) M (fun n=>zero_lt_one.trans_le (one n)) large _ _
      (fun n=>Nat.zero_lt_succ _) A B

#print axioms concrete_reserve_sd
end KiwiLean.R007.BlockFourier.MacroBridge
