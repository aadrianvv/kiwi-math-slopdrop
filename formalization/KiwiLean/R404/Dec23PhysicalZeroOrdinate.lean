import KiwiLean.R404.Dec23PhysicalZeroTentAnchor
import KiwiLean.R404.Dec23CamiaPhysicalCriticalAmplitude
import KiwiLean.R404.Dec23PhysicalFourSixTogether
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23GeometryFourierUpper
/-! Genuine physical central coefficient of Stauffer's local law, stable
through the ENTIRE vanishing scaled-bias window. The ordinary published
critical plane connectivity law, critical one-arm disk limit and critical
polychromatic powers are the only probabilistic premises. No signed
trajectory, finite-cluster tail/atom law, local difference or area input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem physical_zero_ordinate_from_critical_papers {c:ℝ}(hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (camia:CamiaPlaneConnectionLaw)(paper:CriticalPaperLimits centerDisk):
    ∃cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      ∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
        Tendsto (fun n=>((p n:ℝ)-1/2)*(m n:ℝ)^(36/91:ℝ)) atTop (𝓝 0) →
        Tendsto (fun n=>(m n:ℝ)^(96/91:ℝ)*fullVolumeMass (p n) (m n)) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨cV,Vp,tail,mass⟩:=critical_volumes_from_published_connections hc disk camia
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have env:=critical_envelope_from_two_sided_order (half_pos hc) band
  obtain ⟨M,D,price⟩:=env
  obtain ⟨K,K1,four⟩:=(physical_four_six_together paper (half_pos hc) band).1 1 zero_le_one
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc disk ⟨M,D,price⟩ zero_le_one K1 zero_lt_one four
  have upper:=uniform_local_upper_of_actual_geometry zero_le_one G 1 zero_lt_one
  exact ⟨cV,Vp,tail,natural_zero_atom price K1 four hc disk (camia_whole_plane_of_published camia) upper mass⟩

#print axioms physical_zero_ordinate_from_critical_papers
end KiwiLean.R404.Triangular.RecordCross
