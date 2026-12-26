import KiwiLean.R405.PinnedDiskMontel

/-! # The common Fatou neighborhood for disk lifts

The compact pin is fixed for the full family. The neighborhood cannot be taken
after selecting a subsequence in the definition of normality. Here its radius is
the explicit number R(1−ρ)/8, independent of every sequence of indices. The
composing map need only be continuous on the actual disk, not on its closure. -/
namespace KiwiLean.R405
open Set Filter Topology Metric

theorem disk_lifts_have_common_fatou_window {Y I : Type*} [PseudoMetricSpace Y]
    (F : I → ℂ → ℂ) (e : ℂ → Y) {c : ℂ} {R ρ : ℝ} (hR : 0<R) (hρ : ρ<1)
    (hpin : ∀ i, ‖F i c‖≤ρ) (hdiff : ∀ i, DifferentiableOn ℂ (F i) (ball c R))
    (hbound : ∀ i z, z∈ball c R → ‖F i z‖≤1) (he : ContinuousOn e (ball 0 1)) :
    ∃ U ∈ 𝓝 c, ∀ seq : ℕ→I, ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ g : ℂ→Y,
      TendstoLocallyUniformlyOn (fun n z => e (F (seq (φ n)) z)) g atTop U := by
  let d := R*(1-ρ)/8
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨ball c d,ball_mem_nhds c hd,?_⟩
  intro seq
  obtain ⟨r,hr,_,_,g,φ,hφ,H,_,hF,hg⟩ := pinned_holomorphic_disk_subsequence
    (fun n => F (seq n)) hR hρ (fun n => hdiff (seq n)) (fun n => hbound (seq n)) (fun n => hpin (seq n))
  have hr' : r=d := hr
  subst r
  let K := closedBall (0:ℂ) ((1+ρ)/2)
  have hK : K ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))
  have hu : UniformContinuousOn e K := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (he.mono hK)
  have H' := UniformContinuousOn.comp_tendstoUniformlyOn_eventually (s:=K)
    (.of_forall fun n z hz => mem_closedBall_zero_iff.mpr (hF (φ n) z hz))
    (fun z hz => mem_closedBall_zero_iff.mpr (hg z hz)) hu H
  exact ⟨φ,hφ,e ∘ g,(H'.mono ball_subset_closedBall).tendstoLocallyUniformlyOn⟩

#print axioms disk_lifts_have_common_fatou_window
end KiwiLean.R405