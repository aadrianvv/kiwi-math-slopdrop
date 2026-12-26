import KiwiLean.R404.RingRoughPaintMaster

/-! One coarse scale can be selected before any cell mask,
number of marks, or rational bracket. The forbidden set consists
of integer rescalings of the finitely many levels of each raster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def cleanSchedule := cleanRaster ratios count_ratios

def badCells (F : Finset Pixel) :=
  range fun i : ↥(grades (pixels F)) × ℤ => i.1.val/(i.2:ℝ)

def forbidden (S : Finset Index) :=
  ⋃ (t : ℚ) (u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1),
    badCells (allPixels (cleanSchedule S t u tp tu u1))

theorem forbidden_countable (S : Finset Index) : (forbidden S).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_iUnion fun _ => countable_iUnion fun _ => countable_range _

variable {γ : ℝ} {S : Finset Index}

theorem cell_scale (gp : 0 < γ) (free : γ ∉ forbidden S) (t u : ℚ)
    (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    (cellSystem gp).Away (pixels (allPixels (cleanSchedule S t u tp tu u1))) := by
  intro i hi
  change (i:ℝ)*γ ∈ _ at hi
  by_cases zero : (i:ℝ) = 0
  · rw [zero,zero_mul] at hi
    exact (clean_avoids ratios count_ratios S t u tp tu u1).nonzero hi
  apply free
  simp only [forbidden,mem_iUnion]
  exact ⟨t,u,tp,tu,u1,⟨⟨_,hi⟩,i⟩,by dsimp; field_simp⟩

theorem twice : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero,id_eq] using
      ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _) |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul (2:ℝ)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos (by norm_num : (0:ℝ)<2) (show 0 < x from hx)

theorem clean_marks (gp : 0 < γ) (free : γ ∉ forbidden S) (B : Finset Site)
    (k : ℕ) (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    let T := cleanSchedule S t u tp tu u1
    ∀ᵐ y : Tuple k, Function.Injective y →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), FacesApart γ δ (coords y) →
        FacesAvoid γ δ (coords y) (wallSet γ B (allPixels T)) → ReadyRaster γ δ T B y := by
  let T := cleanSchedule S t u tp tu u1
  have a := clean_avoids ratios count_ratios S t u tp tu u1
  filter_upwards [ae_all_iff.mpr (fun i => raster_clear gp B k (T i))] with y clear
  intro inj
  filter_upwards [self_mem_nhdsWithin,twice.eventually (eventually_all.mpr fun i => clear i inj)]
    with δ dp ok ne off i
  have sub : (T i).domain ∪ (T i).left ∪ (T i).right ⊆ allPixels T :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  apply raster_ready gp dp (ok i) a (cell_scale gp free t u tp tu u1) ne off
  · exact fun _ h => sub (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h))))
  · exact fun _ h => sub (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h))))
  exact fun _ h => sub (Finset.mem_union.mpr (.inr h))

#print axioms clean_marks
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
