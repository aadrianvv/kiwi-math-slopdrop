import KiwiLean.R404.Dec23ReferenceSamples
import KiwiLean.R404.Dec23SignedFullVolume
import KiwiLean.R404.Dec23SignedMovingSamples
/-! Genuine physical whole-cluster intensities along EVERY moving mesh with
prescribed limiting signed tilt. Only the ordinary, unconditional, fixed-bias
reference correlations are needed at distinct sampled lattice sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

namespace VolumeRead
theorem signed_common_of_reference {ι σ:Type*}[Nonempty σ]{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:σ→ι→Icc (0:ℝ) 1){lam:ℝ}
    (doses:∀j,Tendsto (fun n=>((p j n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam))
    {c:ℝ}(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (paper:CriticalPaperLimits centerDisk)(tags:SignedReferenceCorrelations lam)
    (f:VolumeRead)(Z:ℝ)(support:∀x:ℝ,Z≤x→f.test x=0):
    ∃v:ℝ,∀j,Tendsto (fun n=>f.full (p j n) (R n)) l (𝓝 v):=by
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  obtain ⟨M,D,env⟩:=critical_envelope_from_two_sided_order (half_pos hc) band
  obtain ⟨K,K1,four⟩:=(physical_four_six_together paper (half_pos hc) band).1 1 zero_le_one
  apply signed_common_full_read inf p (by positivity:0≤|lam|+1) (fun j=>signed_mesh_window inf _ (doses j)) hc disk paper _ f Z support
  intro m mp y inj
  obtain ⟨v,V⟩:=tags mp y inj
  exact ⟨v,fun j=>moving_samples_of_reference env K1 four inf (p j) (doses j) mp y inj V⟩

theorem signed_all_mesh_intensities (f:VolumeRead)(Z:ℝ)(support:∀x:ℝ,Z≤x→f.test x=0)
    {c lam:ℝ}(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (paper:CriticalPaperLimits centerDisk)(tags:SignedReferenceCorrelations lam):
    ∃v:ℝ,∀{ι:Type*}{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]{R:ι→ℝ},Tendsto R l atTop→
      ∀p:ι→Icc (0:ℝ) 1,Tendsto (fun n=>((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam)→
        Tendsto (fun n=>f.full (p n) (R n)) l (𝓝 v):=by
  let q:=nearCriticalProbability lam
  have C:Tendsto (fun r:ℝ=>((q r:ℝ)-(critical:ℝ))*r^(3/4:ℝ)) atTop (𝓝 lam):=
    tendsto_const_nhds.congr' ((canonical_scaled_dose lam).mono (fun _ e=>e.symm))
  obtain ⟨v,V⟩:=signed_common_of_reference (R:=id) tendsto_id (fun _:Unit=>q) (fun _=>C) hc disk paper tags f Z support
  refine ⟨v,?_⟩
  intro ι l _ _ R inf p dose
  let fam:Bool→ι→Icc (0:ℝ) 1:=fun j=>if j then p else q∘R
  have H (j:Bool):Tendsto (fun n=>((fam j n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam):=by
    cases j
    · exact C.comp inf
    · exact dose
  obtain ⟨w,W⟩:=signed_common_of_reference inf fam H hc disk paper tags f Z support
  have idw:w=v:=tendsto_nhds_unique (W false) ((V ()).comp inf)
  exact idw ▸ W true

#print axioms signed_all_mesh_intensities
end VolumeRead
end KiwiLean.R404.Triangular.RecordCross
