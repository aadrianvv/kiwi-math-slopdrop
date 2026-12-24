import KiwiLean.R404.Dec23LogFreeCardinality
import KiwiLean.R404.Dec23CamiaPhysicalCriticalAmplitude
/-! Genuine leading atom AND finite-volume tail for every heterogeneous sequence
of homogeneous physical biases with |2pₙ−1|√n→0. The coefficient is shared by
all such sequences and is strictly positive. Only critical paper connections
and the critical one-arm normalization are inputs; no moving ensemble law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem measure_true_sizes_tail (p:Icc (0:ℝ) 1) (n:ℕ):(siteLaw p).real (trueSizes (Ici n))=finiteClusterVolumeTail p n:=by
  unfold finiteClusterVolumeTail
  congr 1
  ext w
  constructor
  · rintro ⟨m,hm,hit⟩
    change (n:ℕ∞)≤clusterVolume w ∧ clusterVolume w≠⊤
    rw [hit]
    exact ⟨by exact_mod_cast (show n≤m from hm),ENat.natCast_ne_top _⟩
  · rintro ⟨low,fin⟩
    refine ⟨(clusterVolume w).toNat,?_,(ENat.natCast_toNat fin).symm⟩
    simpa only [mem_Ici,ENat.toNat_natCast] using ENat.toNat_le_toNat low fin

theorem moving_finite_tail_amplitude {c κ:ℝ}(hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1) (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0))
    (amp:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 κ)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail (p n) n) atTop (𝓝 κ):=by
  have H:=finite_tail_at_moving_sets hc disk p (fun n=>Ici n) (fun _=>subset_rfl) small
  simp only [measure_true_sizes_tail] at H
  simpa only [mul_sub,sub_add_cancel,zero_add] using H.add amp

theorem true_moving_critical_volumes {c:ℝ}(hc:0<c) (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (camia:CamiaPlaneConnectionLaw):
    ∃κ:ℝ,0<κ ∧ ∀p:ℕ→Icc (0:ℝ) 1,Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)→
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail (p n) n) atTop (𝓝 κ) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass (p n) n) atTop (𝓝 ((5/91:ℝ)*κ)):=by
  obtain ⟨κ,kp,tail,atom⟩:=critical_volumes_from_published_connections hc disk camia
  exact ⟨κ,kp,fun p small=>⟨moving_finite_tail_amplitude hc disk p small tail,moving_critical_atom_amplitude hc disk p small atom⟩⟩

#print axioms moving_finite_tail_amplitude
#print axioms true_moving_critical_volumes
end KiwiLean.R404.Triangular.BoardExposure