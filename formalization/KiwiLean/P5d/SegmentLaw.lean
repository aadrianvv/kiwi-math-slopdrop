import KiwiLean.P5d.SegmentArray
import KiwiLean.P5d.TailMoment

/-! The finite increment grids determine the law of *whole* normalized
segment paths. Thus the closed-cell score really admits the fresh
suffix bound, even though its witnesses need not be mesh points. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d N : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

private def rowApprox (m : ℕ) (y : Fin N → WalkPath d) :=
  fun i ↦ recover m (fun j ↦ normalizedIncrement m j (y i))

private theorem rowApprox_limit {y : Fin N → WalkPath d} (h : ∀ i, y i 0 = 0) :
    Tendsto (fun m ↦ rowApprox m y) atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact recover_limit (f := y i) (h i)

private theorem rowApprox_law (hB : BrownianMesh X μ B) (hN : 0 < N) (m : ℕ) :
    IdentDistrib (fun f ↦ rowApprox m (fun b ↦ segment hN b f)) (rowApprox m)
      (B : Measure (WalkPath d)) (Measure.pi (fun _ : Fin N ↦ (B : Measure (WalkPath d)))) := by
  let G (u : Fin N × Fin (m+1) → VectorD d) (b : Fin N) :=
    recover m (fun j ↦ u (b,j))
  have hg : Measurable G := measurable_pi_iff.mpr (fun b ↦
    (recover_measurable m).comp (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply (b,j))))
  exact (hB.segment_array hN m).comp hg

theorem BrownianMesh.segment_law (hB : BrownianMesh X μ B) (hN : 0 < N) :
    IdentDistrib (fun f b ↦ segment hN b f) (id : (Fin N → WalkPath d) → _)
      (B : Measure (WalkPath d)) (Measure.pi (fun _ : Fin N ↦ (B : Measure (WalkPath d)))) := by
  apply identical_limits (rowApprox_law hB hN)
  · refine Eventually.of_forall (fun f ↦ rowApprox_limit (y := fun b ↦ segment hN b f) ?_)
    intro b
    change Real.sqrt N • (zoom hN f b 0 - zoom hN f b 0) = 0
    rw [sub_self,smul_zero]
  · have hs : ∀ᵐ y ∂(Measure.pi (fun _ : Fin N ↦ (B : Measure (WalkPath d)))),
        ∀ b : Fin N, y b 0 = 0 :=
      ae_all_iff.mpr (fun b ↦
        (measurePreserving_eval (fun _ : Fin N ↦ (B : Measure (WalkPath d))) b).quasiMeasurePreserving.ae
          hB.start)
    filter_upwards [hs] with y hy
    exact rowApprox_limit hy

theorem BrownianMesh.segment_map (hB : BrownianMesh X μ B) (hN : 0 < N) (b : Fin N) :
    (B : Measure (WalkPath d)).map (segment hN b) = (B : Measure (WalkPath d)) := by
  have he := ((hB.segment_law hN).comp (measurable_pi_apply b)).map_eq
  exact he.trans (measurePreserving_eval (fun _ : Fin N ↦ (B : Measure (WalkPath d))) b).map_eq

theorem BrownianMesh.wordIID (hB : BrownianMesh X μ B) (hN : 0 < N) :
    WordIID (segmentWord (d := d) hN) (B : Measure (WalkPath d)) N := by
  have he : (fun b : Fin N ↦ fun f : WalkPath d ↦ segmentWord hN f b.val) =
      fun b ↦ segment hN b := by
    funext b f
    exact segmentWord_val hN f b.isLt
  constructor
  · exact (extendWord_measurable N).comp
      (measurable_pi_iff.mpr (segment_measurable (d := d) hN))
  · rw [he]
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun b ↦ (segment_measurable (d := d) hN b).aemeasurable)).mpr
    rw [(hB.segment_law hN).map_eq,Measure.map_id]
    simp_rw [hB.segment_map hN]
  · intro i j
    change IdentDistrib ((fun b : Fin N ↦ fun f ↦ segmentWord hN f b.val) i)
      ((fun b : Fin N ↦ fun f ↦ segmentWord hN f b.val) j) _ _
    rw [he]
    exact ⟨(segment_measurable _ _).aemeasurable,(segment_measurable _ _).aemeasurable,
      (hB.segment_map hN i).trans (hB.segment_map hN j).symm⟩

theorem BrownianMesh.cell_geometric (hB : BrownianMesh X μ B) (hN : 0 < N) :
    Geometric (B : Measure (WalkPath d)) (count N) (tailWidth (cellMean N B)) := by
  have hh := ((path_wordScore d).restart (hB.wordIID hN)).geometric
  have he : wordPrefix ((pathLetter d).score (· ≤ ·)) (segmentWord hN) N = count N :=
    funext (segment_score hN)
  intro j
  specialize hh j
  unfold reaches at hh
  rw [he] at hh
  exact hh

theorem BrownianMesh.cell_second (hB : BrownianMesh X μ B) (hN : 0 < N) :
    cellSecond N B ≤ 54*(cellMean N B)^2 := by
  have hm : 1 ≤ cellMean N B := by
    have hi : Integrable (fun f : WalkPath d ↦ (count N f:ℝ)) (B : Measure (WalkPath d)) :=
      integrable_layers (φ := fun k ↦ (k:ℝ)) _ (count_le N)
        (fun j ↦ (count_closed N j).measurableSet) (by simp)
    have hle : (fun _ : WalkPath d ↦ (1:ℝ)) ≤ fun f ↦ (count N f:ℝ) :=
      fun f ↦ by
        change (1:ℝ) ≤ (count N f:ℝ)
        exact_mod_cast (show 1 ≤ count N f from count_pos hN f)
    simpa only [integral_const,probReal_univ,one_smul,cellMean] using
      integral_mono (integrable_const _) hi hle
  refine ((hB.cell_geometric hN).second (tailWidth_pos _) (count_le N)
    (fun j ↦ (count_closed N j).measurableSet)).trans ?_
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (tailWidth_bound hm) 2
  linarith only [hsq]

#print axioms BrownianMesh.segment_law
#print axioms BrownianMesh.cell_geometric
#print axioms BrownianMesh.cell_second
end
end KiwiLean.P5d
