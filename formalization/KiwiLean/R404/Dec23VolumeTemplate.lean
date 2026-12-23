import KiwiLean.R404.Dec23ContinuousTentAverage
import KiwiLean.R404.Dec23DyadicVolumeEvent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Genuine bounded continuous template of the finite cluster size.
Infinity has ENat.toNat equal to zero; its contribution is zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology BigOperators Classical

def areaTemplate (n:ℕ)(v:ℝ)(ω:Config):ℝ:=
  volumeTent ((((clusterVolume ω).toNat:ℝ)/(n:ℝ)-1)/v)

theorem volumeTent_nonneg (u:ℝ):0≤volumeTent u:=le_max_left _ _
theorem volumeTent_le_one (u:ℝ):volumeTent u≤1:=max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem integrable_volume_tent_of_cardinal (p:Icc (0:ℝ) 1)(f:ℕ∞→ℝ):
    Integrable (fun ω=>volumeTent (f (clusterVolume ω))) (siteLaw p):=by
  have M:Measurable f:=measurable_of_countable f
  apply (integrable_const (1:ℝ)).mono' (volumeTent_cont.measurable.comp (M.comp measurable_clusterVolume)).aestronglyMeasurable
  apply Eventually.of_forall;intro ω
  change ‖volumeTent (f (clusterVolume ω))‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (volumeTent_nonneg _)]
  exact volumeTent_le_one _

theorem areaTemplate_supported {n:ℕ}(np:0<n){v:ℝ}(vp:0<v)(vhalf:v≤1/2)(ω:Config)
    (miss:ω∉dyadicFiniteVolumeBand n):areaTemplate n v ω=0:=by
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  let k:ℕ:=(clusterVolume ω).toNat
  change volumeTent (((k:ℝ)/(n:ℝ)-1)/v)=0
  by_cases small:k≤n
  · apply volumeTent_zero (Or.inl _)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one nn).mpr (Nat.cast_le.mpr small))) vp.le
  · have kn:n<k:=lt_of_not_ge small
    have non:clusterVolume ω≠⊤:=by
      intro top
      have kz:k=0:=by simp [k,top]
      omega
    have kc:((k:ℕ):ℕ∞)=clusterVolume ω:=ENat.natCast_toNat non
    have large:2*n≤k:=by
      by_contra! h
      apply miss
      change (n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<((2*n:ℕ):ℕ∞)
      rw [←kc]
      exact ⟨by exact_mod_cast kn.le,by exact_mod_cast h⟩
    apply volumeTent_zero (Or.inr _)
    apply (le_div_iff₀ vp).mpr
    have big:(2:ℝ)≤(k:ℝ)/(n:ℝ):=(le_div_iff₀ nn).mpr (by exact_mod_cast large)
    linarith only [vhalf,big]

#print axioms integrable_volume_tent_of_cardinal
#print axioms areaTemplate_supported
end KiwiLean.R404.Triangular.RecordCross
end
