import KiwiLean.R404.TriangularOrdinaryAnnulusLower
import KiwiLean.R404.TriangularOrdinaryTrialRatio

/-!
# Discharging the ordinary arm-ratio input

At each inside-out trial, both the upper and lower bounds have
the same physical ratio to the power 5/48. Only a fixed numerical
factor is lost in passing between max-coordinate boxes and disks.
The common cutoff d is chosen before all trial parameters and paths.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology
noncomputable section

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

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
  {f : σ → NearCriticalMultipointPath z o lam} {b₀ c η K : ℝ}

/-- The exact circuit input retained after eliminating the ratio. -/
def MultipointCircuitBounds (f : σ → NearCriticalMultipointPath z o lam)
    (b₀ : ℝ) (q : ℝ≥0) : Prop :=
  ∀ j b, 0 < b → b < b₀ → ∀ᶠ R in atTop, ∀ (i : ι) (t : ℕ),
    20 ≤ t → (t : ℝ) ≤ b*R/8 →
    (q : ℝ≥0∞) ≤ siteLaw ((f j).p R) (openSurroundingCircuit ((f j).points R i) t)

theorem MultipointMultiPower.ordinary (multi : MultipointMultiPower f b₀ K)
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η)
    {q : ℝ≥0} (circ : MultipointCircuitBounds f b₀ q) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ Karm : ℝ≥0, 1 ≤ Karm ∧ MultipointOrdinaryInputs f d q Karm := by
  obtain ⟨d,hd,M,D,env,good⟩ := multi.range hb₀ hK hc hη disk
  refine ⟨d,hd,Pivotal.ratioCoeff M D K c,le_max_left _ _,?_,?_⟩
  · exact fun j b hb hbd => circ j b hb (hbd.trans_le hd.2)
  intro j b δ ν hn h₁ h₂ hbd
  have hb : 0 < b := by linarith only [hn,h₁,h₂]
  obtain ⟨C,_,round⟩ := (f j).boundedRounding
  filter_upwards [good j b hb hbd,round,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4/ν),eventually_ge_atTop (C/ν)] with R h rn hR size large
  intro i k hk
  have a := (div_le_iff₀ hn).mp size
  have c := (div_le_iff₀ hn).mp large
  obtain ⟨lo,hi⟩ := history_scale_bounds hn h₁ h₂ hR (by linarith only [a]) hk
  exact Pivotal.trial_ratio env hK hc h.1 h.2 hR (rn i)
    (by linarith only [a,lo]) hi (by linarith only [c,lo])

end
end KiwiLean.R404.Triangular
