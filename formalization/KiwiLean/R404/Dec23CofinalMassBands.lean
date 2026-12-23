import KiwiLean.R404.Dec23CofinalAperturePrice
import KiwiLean.R404.Dec23WeakBandOccupation
import KiwiLean.R404.Dec23CriticalDyadicBand
import KiwiLean.R404.Dec23DirectCriticalTail
/-! Critical leading lattice law from ordinary weak convergence of one
bounded-domain unrooted cluster statistic on a cofinal sequence of excisions.
The limiting laws need not be coupled, and their means are not assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

/-- The apertures may be chosen at continuity levels of the unmarked
continuum ensemble. In particular no hypothesis that any predetermined
radius avoids an atom of a cluster-area measure is needed. -/
def OrdinaryBandApertures : Prop :=
  ∀ h:ℕ,0<h→∃ β A:ℝ,0<β ∧ β≤1/(8*(h:ℝ)) ∧ (h:ℝ)≤A ∧
    ∃ ν:ProbabilityMeasure ℝ,Tendsto (fun n:ℕ=>spatialBandLaw critical 0 n
       ⌈A*volumeRadius n⌉₊ ⌊β*volumeRadius n⌋₊) atTop (𝓝 ν)

theorem cofinal_critical_unrooted_band {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (ordinary:OrdinaryBandApertures):
    ∃ a:ℝ,Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw critical).real (dyadicFiniteVolumeBand n)) atTop (𝓝 a):=by
  apply critical_band_of_cofinal_marginal_tests (C:=0) hc disk
  intro h hp
  obtain ⟨β,A,βp,βsmall,Alow,ν,hν⟩:=ordinary h hp
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit hc disk
  let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
  let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
  have window:=area_aperture_window hp βp βsmall Alow
  have arm (x:Site) (L:ℕ) (lp:0<L):(siteLaw critical).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius lp];exact (arms _ lp).2
  have mean:=macroscopic_band_of_ordinary_law 0 m t Kp.le (half_pos βp) (window.mono
    (fun n H=>⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun x L lp _=>arm x L lp⟩)) hν
  refine ⟨β,A,βp,βsmall,Alow,apertureMass β A,_,mean,?_⟩
  exact Eventually.of_forall (fun n=>by simp)

theorem critical_leading_of_convergent_band {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (asym:∃a:ℝ,Tendsto criticalBandMass atTop (𝓝 a)):
    ∃ cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨a,hs⟩:=asym
  let d:ℝ:=1-(2:ℝ)^(-(5/91:ℝ))
  have dp:0<d:=sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let cV:=a/d
  have sc:(1-(2:ℝ)^(-(5/91:ℝ)))*cV=a:=by change d*(a/d)=a;field_simp [dp.ne']
  have tail:=(critical_tail_amplitude_iff_one_band (cV:=cV) hc disk).mpr (sc.symm ▸ hs)
  obtain ⟨b,B,bp,_,lo⟩:=critical_finite_tail_two_sided_from_disk hc disk
  have low: b≤cV:=by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tail
    filter_upwards [lo,eventually_gt_atTop (0:ℕ)] with n nn np
    have e:=nn.1
    rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _)] at e
    simpa only [mul_comm] using e
  exact ⟨cV,bp.trans_le low,tail,by simpa only [show (1+5/91:ℝ)=96/91 by norm_num] using (critical_mass_limit_iff_tail_limit hc disk).mpr tail⟩

theorem critical_leading_of_ordinary_mass_bands {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (ordinary:OrdinaryBandApertures):
    ∃ cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)) :=
  critical_leading_of_convergent_band hc disk (cofinal_critical_unrooted_band hc disk ordinary)

#print axioms cofinal_critical_unrooted_band
#print axioms critical_leading_of_ordinary_mass_bands
end KiwiLean.R404.Triangular.RecordCross
end
