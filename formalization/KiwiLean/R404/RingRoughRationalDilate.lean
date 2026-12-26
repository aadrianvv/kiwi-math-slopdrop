import KiwiLean.R404.RingRoughRationalSelect

/-! Dilation uses another integer mesh of the same single-mesh
sequence. The rounded translation of the sampling window preserves
the entire field law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def magnify (s : ℝ) (n : ℕ) := ⌊s*meshRadius n⌋₊

def displacement (c : ℝ × ℝ) (s : ℝ) (n : ℕ) : Site :=
  (baseLine (c.1*(1-s)) n,baseLine (c.2*(1-s)) n)

def enlarged (c : ℝ × ℝ) (s : ℝ) (d : Tile) :=
  offset (displacement c s) (d ∘ magnify s)

variable {s : ℝ}

theorem magnify_big (sp : 0 < s) : Tendsto (magnify s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (mesh_big.const_mul_atTop sp)

theorem magnify_ratio (sp : 0 < s) :
    Tendsto (fun n => meshRadius (magnify s n) / meshRadius n) atTop (𝓝 s) := by
  have sm := (Slope.floor s).add 1
  unfold Slope at sm
  refine sm.congr fun n => ?_
  simp only [magnify,show meshRadius ⌊s*meshRadius n⌋₊ = (⌊s*meshRadius n⌋₊:ℝ)+1 by rfl,
    ← Int.natCast_floor_eq_floor (mul_nonneg sp.le (mesh_pos n).le),Int.cast_add,Int.cast_one,
    Int.cast_natCast]

theorem Slope.magnify {f : Level} {x : ℝ} (a : Slope f x) (sp : 0 < s) :
    Slope (f ∘ Banks.magnify s) (x*s) := by
  unfold Slope at *
  apply ((a.comp (magnify_big sp)).mul (magnify_ratio sp)).congr
  intro n
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (mesh_pos _).ne']

theorem Limit.enlarged {d : Tile} {w : Seam.Window} (a : Limit d w) (c : ℝ × ℝ) (sp : 0 < s) :
    Limit (Banks.enlarged c s d) (expand c s w) :=
  ⟨(a.xl.magnify sp).plus (Slope.floor _),(a.xh.magnify sp).plus (Slope.floor _),
   (a.yl.magnify sp).plus (Slope.floor _),(a.yh.magnify sp).plus (Slope.floor _)⟩

theorem mem_offset (d : Tile) (c : ℕ → Site) (n : ℕ) (x : Site) :
    x ∈ (offset c d n).sites ↔ x - c n ∈ (d n).sites := by
  simp only [offset,Rect.sites,Set.mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub]
  omega

theorem mem_enlarged {d : Tile} {c : ℝ × ℝ} {n : ℕ} {x : Site}
    (h : x ∈ (enlarged c s d n).sites) : -displacement c s n + x ∈ (d (magnify s n)).sites := by
  rw [enlarged,mem_offset,sub_eq_neg_add] at h
  exact h

#print axioms Limit.enlarged
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
