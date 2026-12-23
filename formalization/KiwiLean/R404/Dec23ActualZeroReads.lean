import KiwiLean.R404.Dec23CriticalVolumeRead
import KiwiLean.R404.Dec23PhysicalZeroMoment
import KiwiLean.R404.Dec23PhysicalZeroDisk
import KiwiLean.R404.Dec23SignedClippedWeakTransfer
/-! Genuine physical zero-tilt stability for the whole finite-cardinality
law tested against any bounded continuous observable vanishing up to unit
mass. Neither a moving tagged limit nor a tilted area law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
namespace VolumeRead

theorem physical_zero_read {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]
    {M D J c:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    (hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(camia:CamiaWholePlaneMultipoints)
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)) (f:VolumeRead):
    Tendsto (fun n=>f.full (p n) (R n)-f.full critical (R n)) l (𝓝 0):=by
  apply f.full_change inf p (fun _=>critical)
  · intro K _
    obtain ⟨A,A0,arms⟩:=zero_radius_prices env J1 four inf p small K
    obtain ⟨v,P,Q⟩:=signed_clipped_weak_of_tag_comparison inf p K A0 hc disk camia arms
      (physical_zero_tag_change env J1 four inf p small)
    apply f.visible_change inf p (fun _=>critical) K P
    exact (Q.comp inf).congr (fun n=>(signed_critical_measure (R n) K).symm)
  · intro K Kp;exact physical_zero_scaled_disk_aperture env J1 four disk inf p small Kp
  · intro K Kp;exact (critical_aperture Kp disk).comp inf

theorem zero_all_paths (f:VolumeRead){M D J c:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    (hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(camia:CamiaWholePlaneMultipoints):
    ∃A:ℝ,∀{ι:Type*}{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]{R:ι→ℝ},Tendsto R l atTop→∀p:ι→Icc (0:ℝ) 1,
      Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0) →Tendsto (fun n=>f.full (p n) (R n)) l (𝓝 A):=by
  obtain ⟨A,law⟩:=f.critical_read_limit hc disk camia
  refine ⟨A,?_⟩
  intro ι l _ _ R inf p small
  have H:=(physical_zero_read env J1 four hc disk camia inf p small f).add (law.comp inf)
  rw [zero_add] at H
  exact H.congr (fun _=>sub_add_cancel _ _)

#print axioms physical_zero_read
#print axioms zero_all_paths
end VolumeRead
end KiwiLean.R404.Triangular.RecordCross