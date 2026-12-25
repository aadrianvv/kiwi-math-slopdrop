import KiwiLean.R398.Dec25StripStitch
import KiwiLean.R398.Dec24ElementaryAnnularSearch
/-! Exact proof split from R398/StripRSWUnconditional; no new RSW assumption. -/
namespace KiwiLean.R398.Arm.RingRSW
open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

theorem stripCross_equal_axis (n : ℕ) :
    stripCross n = horizontalRect 0 0 (803*n) n := by
  have hs : strip n = axisRectangle 0 0 (803*n) n := by
    ext z
    simp only [strip,axisRectangle,mem_ofPred_eq,mem_prod,mem_Icc,zero_add,and_assoc]
  simp [stripCross,horizontalRect,hs]

theorem big_strip_lower {n : ℕ} (hn : 32 ≤ n) :
    p0^40001 ≤ (siteLaw critical).real (stripCross n) := by
  let k := n/16
  have hk : 2 ≤ k := by dsimp [k]; omega
  have bound : 803*n ≤ 16*k+20000*k := by dsimp [k] at *; omega
  have height : 15*k ≤ n := by dsimp [k]; omega
  rw [stripCross_equal_axis]
  exact (grown_stitched_lower hk 20000).trans
    (measureReal_mono (horizontalRect_shorten (by omega) bound height))

theorem small_strip_from_opened_box {n : ℕ} (hn : n < 32)
    {ω : Config} (h : boxAround 0 26000 ⊆ openSites ω) : ω ∈ stripCross n := by
  rw [stripCross_equal_axis]
  have hW : (0:ℤ) ≤ ((803*n:ℕ):ℤ) := by positivity
  have p : Walk (Icc 0 ((803*n:ℕ):ℤ) ×ˢ ({0} : Set ℤ) : Set Site) (0,0) ((803*n:ℕ),0) :=
    walk_integer_row (mem_singleton _) ⟨le_rfl,hW⟩ ⟨hW,le_rfl⟩
  refine ⟨(0,0),((803*n:ℕ),0),rfl,by simp,p.mono ?_⟩
  intro z hz
  have hx₀ : 0 ≤ z.1 := hz.1.1
  have hx₁ : z.1 ≤ ((803*n:ℕ):ℤ) := hz.1.2
  have hy : z.2=0 := hz.2
  have hz' : z ∈ boxAround 0 26000 := by
    apply mem_boxAround_zero.mpr
    change max z.1.natAbs z.2.natAbs ≤ 26000
    omega
  exact ⟨h hz',⟨⟨hx₀,by simpa using hx₁⟩,⟨hy.symm.le,by rw [hy]; positivity⟩⟩⟩


end
end KiwiLean.R398.Arm.RingRSW
