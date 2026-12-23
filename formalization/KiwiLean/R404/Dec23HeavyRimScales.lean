import KiwiLean.R404.Dec23HeavyRimEscape
import KiwiLean.R404.Dec23EuclideanNoArm
/-! Fixed physical crop selection. For a test with bounded volume
support Z choose the first heavy annulus ∼R large enough to exceed
Z R^d sites; arbitrary numbers of further geometric annuli still
fit inside a fixed (generation-dependent) macroscopic crop. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set Filter Real MeasureTheory RecordCross KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem macroscopic_crop_scale {k:ℝ}(kp:0<k)(Z:ℝ):
    ∃T:ℝ,1≤T ∧ ∀n:ℕ,∃K:ℝ,0<K ∧ ∀ᶠ R:ℝ in atTop,
     20≤⌈T*R⌉₊ ∧ ⌊R⌋₊≤32*⌈T*R⌉₊ ∧ 640*stride ⌈T*R⌉₊ n≤⌊euclideanCutoffBoxScale K*R⌋₊ ∧
     Z*R^volumeExponent≤(reservoirCoreThreshold k (8*⌈T*R⌉₊):ℝ):=by
  let c:=coreFirstConstant k/2
  have cp:0<c:=half_pos (coreFirstConstant_pos kp)
  have dp:0<volumeExponent:=by norm_num [volumeExponent]
  have grows:Tendsto (fun u:ℝ=>c*u^volumeExponent) atTop atTop:=(tendsto_rpow_atTop dp).const_mul_atTop cp
  obtain ⟨T,hit,tp⟩:=((grows.eventually_ge_atTop Z).and (eventually_ge_atTop (1:ℝ))).exists
  refine ⟨T,tp,fun n=>?_⟩
  let K:=640*(T+1)*(32:ℝ)^n
  have Kp:0<K:=by dsimp only [K];positivity
  refine ⟨K,Kp,?_⟩
  filter_upwards [eventually_ge_atTop (20:ℝ)] with R high
  have r1:1≤R:=by linarith
  have rp:0<R:=zero_lt_one.trans_le r1
  let t:=⌈T*R⌉₊
  have rl:R≤T*R:=le_mul_of_one_le_left rp.le tp
  have low:T*R≤(t:ℝ):=Nat.le_ceil _
  have top:(t:ℝ)≤(T+1)*R:=by
    have E:=Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans tp) rp.le)
    change (t:ℝ)<T*R+1 at E
    linarith only [E,r1]
  have w:20≤t:=by exact_mod_cast (high.trans (rl.trans low))
  have small:⌊R⌋₊≤t:=by exact_mod_cast ((Nat.floor_le rp.le).trans (rl.trans low))
  have cap:640*stride t n≤⌊euclideanCutoffBoxScale K*R⌋₊:=by
    apply Nat.le_floor
    dsimp only [stride]
    push_cast
    calc 640*((t:ℝ)*(32:ℝ)^n)≤640*((T+1)*R*(32:ℝ)^n):=by gcongr
         _= K*R:=by dsimp only [K];ring
         _≤euclideanCutoffBoxScale K*R:=by
           apply mul_le_mul_of_nonneg_right _ rp.le
           exact (by linarith only [Kp]:K≤2*K).trans (le_max_right _ _)
  have mul:Z*R^volumeExponent≤c*((8*t:ℕ):ℝ)^volumeExponent:=by
    calc _≤(c*T^volumeExponent)*R^volumeExponent:=
             mul_le_mul_of_nonneg_right hit (Real.rpow_nonneg rp.le _)
         _=c*(T*R)^volumeExponent:=by rw [Real.mul_rpow (zero_le_one.trans tp) rp.le,mul_assoc]
         _≤_:=by
           apply mul_le_mul_of_nonneg_left _ cp.le
           exact Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans tp) rp.le) (low.trans (by push_cast; linarith only [(Nat.cast_nonneg t:0≤(t:ℝ))])) dp.le
  exact ⟨w,by omega,cap,mul.trans (reservoirCoreThreshold_lower k _)⟩

#print axioms macroscopic_crop_scale
end KiwiLean.R404.Triangular.HeavyRim
