import KiwiLean.R404.Dec23RswTrialRatio
import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.TriangularMultipointLimitInputs
/-! Genuine ordinary inputs at *every* block of every inside-out arm
exploration, using true RSW strips only. Fixed outer cutoffs need not
supply any critical arm lower bound or arm exponent for this step. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
theorem history_scale_bounds {ν δ b R : ℝ} (hν : 0 < ν)
    (hδ : 136*ν ≤ δ) (hB : 200*δ ≤ b) (hR : 0 < R)
    (hRν : 1 ≤ R*ν) {k : ℕ} (hk : k < insideOutBlockCount ν δ) :
    16*R*ν ≤ (insideOutHistoryScale R ν k:ℝ) ∧
    1600*(insideOutHistoryScale R ν k:ℝ) ≤ b*R := by
  let X := δ/(136*ν)
  have one : 1 ≤ X := (le_div_iff₀ (by positivity : 0 < 136*ν)).mpr (by simpa using hδ)
  have lp : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have le : (k:ℝ) ≤ Real.log X / Real.log 64 := by
    exact (Nat.cast_le.mpr hk.le).trans (Nat.floor_le (div_nonneg (Real.log_nonneg one) lp.le))
  have pow : (64:ℝ)^k ≤ X := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) le).trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<64),show Real.log 64*(Real.log X/Real.log 64) = Real.log X by field_simp,
      Real.exp_log (zero_lt_one.trans_le one)]
  have l : 16*R*ν ≤ (insideOutHistoryStart R ν:ℝ) := Nat.le_ceil _
  have u : (insideOutHistoryStart R ν:ℝ) ≤ 17*R*ν := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 16*R*ν by positivity)
    change (insideOutHistoryStart R ν:ℝ) < 16*R*ν+1 at h
    linarith only [h,hRν]
  unfold insideOutHistoryScale
  push_cast
  constructor
  · exact l.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64)))
  have cap := mul_le_mul u pow (by positivity) (by positivity)
  have eq : 17*R*ν*X = δ*R/8 := by unfold X;field_simp;ring
  linarith only [cap,eq,mul_le_mul_of_nonneg_right hB hR.le]


theorem ordinary_from_true_strips {ι σ:Type*}{z:ι→PhysicalPlane}{o:ι}{lam a q:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam)(ap:0<a)(qp:0<q)
    (strips:∀j,∀ᶠ R:ℝ in atTop,StripWindow ((f j).p R) q ⌊a*R⌋₊):
    ∃u K:ℝ≥0,0<u ∧ u<1 ∧ 1≤K ∧ MultipointOrdinaryInputs f a u K:=by
  let v:=min ((q^41)^4) (1/2:ℝ)
  have vp:0<v:=lt_min (by positivity) (by norm_num)
  let u:ℝ≥0:=⟨v,vp.le⟩
  have up:0<u:=vp
  have u1:u<1:=show v<1 from (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨u,trialRswCoeff v q,up,u1,le_max_left _ _,?_,?_⟩
  · intro j b bp ba
    filter_upwards [strips j,((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually_ge_atTop (1:ℝ),eventually_gt_atTop (0:ℝ)]
      with R strip large rp
    intro i t wide small
    have cap:(t:ℝ)≤a*R:=by nlinarith only [small,mul_lt_mul_of_pos_right ba rp,mul_pos bp rp]
    have mpos:1≤⌊a*R⌋₊:=Nat.le_floor (by simpa only [Nat.cast_one,id_eq] using large)
    have tm:t≤⌊a*R⌋₊:=Nat.le_floor cap
    have ringPrice:=strip.open_circuit mpos ((f j).points R i) wide (j:=20) (by decide) (by omega)
    apply (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (measure_ne_top _ _)).mp
    exact (min_le_left _ _).trans ringPrice
  · intro j b δ ν hn h₁ h₂ ba
    have bp:0<b:=by linarith only [hn,h₁,h₂]
    obtain ⟨C,_,round⟩:=(f j).boundedRounding
    filter_upwards [strips j,round,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (64/ν),eventually_ge_atTop (C/ν),
      ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually_ge_atTop (1:ℝ)] with R strip rnd rp size large aR
    intro i k hk
    have S:64≤R*ν:=(div_le_iff₀ hn).mp size
    have Cg:C≤R*ν:=(div_le_iff₀ hn).mp large
    obtain ⟨lo,hi⟩:=history_scale_bounds hn h₁ h₂ rp (by linarith only [S]) hk
    let H:=insideOutHistoryScale R ν k
    have W:1024≤H:=by exact_mod_cast (show (1024:ℝ)≤H by linarith only [lo,S])
    have mpos:1≤⌊a*R⌋₊:=Nat.le_floor (by simpa only [Nat.cast_one,id_eq] using aR)
    have wh:(36*H:ℕ)≤⌊a*R⌋₊:=by
      apply Nat.le_floor
      rw [Nat.cast_mul,Nat.cast_ofNat]
      change 1600*(H:ℝ)≤b*R at hi
      nlinarith only [hi,mul_lt_mul_of_pos_right ba rp,(Nat.cast_nonneg H:0≤(H:ℝ))]
    have P:=strip.open_circuit mpos ((f j).points R i) (t:=36*H) (by omega) (j:=20) (by decide) (by omega)
    apply rsw_source_ratio rp (rnd i) (by linarith only [lo,Cg]) W hi strip (by omega) vp
    exact (min_le_left _ _).trans P

#print axioms ordinary_from_true_strips
end KiwiLean.R404.Triangular.PlaneFusion