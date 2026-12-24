import KiwiLean.R404.Dec23LogFreeTailVariation
import KiwiLean.R404.Dec23FinitePhysicalTail
/-! True signed moving tail limit under the root-size entropy aperture. -/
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


#print axioms measure_true_sizes_tail
#print axioms moving_finite_tail_amplitude
end KiwiLean.R404.Triangular.BoardExposure