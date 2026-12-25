import KiwiLean.R404.RingRoughMarkInterior

/-! Masking by whole coarse cells has a constant effect throughout
each sufficiently small painted square, for almost every tuple. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Metric
open scoped Topology Classical

theorem floor_stays {x : ℝ} (off : x ∉ range (Int.cast : ℤ → ℝ)) :
    ∀ᶠ z in 𝓝 x, ⌊z⌋ = ⌊x⌋ := by
  have lt : (⌊x⌋:ℝ) < x := (Int.floor_le x).lt_of_ne (fun eq => off ⟨_,eq⟩)
  filter_upwards [Ioo_mem_nhds lt (Int.lt_floor_add_one x)] with z hz
  exact Int.floor_eq_iff.mpr ⟨hz.1.le,hz.2⟩

theorem label_at_scale (γ : ℝ) (n : ℕ) (x : Site) :
    cell ⌊γ*meshRadius n⌋₊ x = latticeFloorSite 1 ((scale γ n)⁻¹ • latticeCoordinates x) := by
  have eq : latticeFloorSite (scale γ n) ((scale γ n)⁻¹ • latticeCoordinates x) = x := by
    simp [latticeFloorSite,latticeCoordinates,← mul_assoc,mul_inv_cancel₀ (scale_pos γ n).ne']
  exact (congrArg (cell ⌊γ*meshRadius n⌋₊) eq.symm).trans (label_floor ..)

theorem paint_cell {γ : ℝ} (gp : 0 < γ) (k : ℕ) :
    ∀ᵐ y : Tuple k, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ i,
      ∀ x ∈ boxAround (points γ n y i) ⌊δ*meshRadius n⌋₊,
        cell ⌊γ*meshRadius n⌋₊ x = latticeFloorSite 1 (y i) := by
  filter_upwards [marks_off_lines k (countable_range (Int.cast : ℤ → ℝ))] with y off
  have localP (i : Fin k) : ∀ᶠ z in 𝓝 (y i), latticeFloorSite 1 z = latticeFloorSite 1 (y i) := by
    filter_upwards [(continuous_fst.tendsto (y i)).eventually (floor_stays (off i).1),
      (continuous_snd.tendsto (y i)).eventually (floor_stays (off i).2)] with z xw yw
    simp [latticeFloorSite,xw,yw]
  have ok (i : Fin k) := paint_inside (γ:=γ) (y:=y) (i:=i) (scale_pos γ) gp
    (fun n => (Nat.lt_floor_add_one _).le) ((tendsto_roundedCoordinates (y i)).comp (scale_big gp))
    (localP i)
  filter_upwards [eventually_all.mpr ok] with δ fine
  filter_upwards [eventually_all.mpr fine] with n good
  exact fun i x hx => (label_at_scale γ n x).trans (good i x hx)

#print axioms paint_cell
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
