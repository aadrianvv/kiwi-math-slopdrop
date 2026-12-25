import KiwiLean.R404.RingRoughBareSnapshot

/-! Almost every integrated tuple avoids any prescribed countable
family of coarse or raster lines. A neighbourhood on which a physical
predicate is constant then contains the entire moving paint square. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Metric
open scoped Topology Classical

theorem marks_off_lines (k : ℕ) {A : Set ℝ} (ct : A.Countable) :
    ∀ᵐ y : Tuple k, ∀ i, (y i).1 ∉ A ∧ (y i).2 ∉ A := by
  have off : ∀ᵐ x : ℝ, x ∉ A := compl_mem_ae_iff.mpr (ct.measure_zero _)
  have both : ∀ᵐ x : ℝ × ℝ, x.1 ∉ A ∧ x.2 ∉ A :=
    ((Measure.quasiMeasurePreserving_fst (μ:=(MeasureTheory.volume : Measure ℝ)) (ν:=(MeasureTheory.volume : Measure ℝ))).ae off).and
      ((Measure.quasiMeasurePreserving_snd (μ:=(MeasureTheory.volume : Measure ℝ)) (ν:=(MeasureTheory.volume : Measure ℝ))).ae off)
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => (MeasureTheory.volume : Measure (ℝ × ℝ))) i).ae both

theorem paint_inside {k : ℕ} {γ : ℝ} {y : Tuple k} {i : Fin k} {R : ℕ → ℝ}
    (rp : ∀ n, 0 < R n) {c : ℝ} (cp : 0 < c)
    (low : ∀ n, c*meshRadius n ≤ R n) {p : ℝ × ℝ}
    (lim : Tendsto (fun n => (R n)⁻¹ • latticeCoordinates (points γ n y i)) atTop (𝓝 p))
    {P : ℝ × ℝ → Prop} (localP : ∀ᶠ z in 𝓝 p, P z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ∀ x ∈ boxAround (points γ n y i) ⌊δ*meshRadius n⌋₊,
        P ((R n)⁻¹ • latticeCoordinates x) := by
  obtain ⟨r,rr,ok⟩ := Metric.eventually_nhds_iff_ball.mp localP
  have small : 0 < r/2*c := mul_pos (half_pos rr) cp
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds small).filter_mono nhdsWithin_le_nhds] with δ dp fine
  filter_upwards [Metric.tendsto_nhds.mp lim _ (half_pos rr)] with n near
  intro x hx
  apply ok
  have near' : dist ((R n)⁻¹ • latticeCoordinates (points γ n y i))
      ((R n)⁻¹ • latticeCoordinates x) < r/2 := by
    rw [dist_scaledCoordinates (rp n),div_lt_iff₀ (rp n)]
    have inside : (latticeDist (points γ n y i) x:ℝ) ≤ δ*meshRadius n :=
      (Nat.cast_le.mpr hx).trans (Nat.floor_le (mul_nonneg (show 0 ≤ δ from le_of_lt dp) (mesh_pos n).le))
    have step := mul_lt_mul_of_pos_right fine (mesh_pos n)
    exact inside.trans_lt (step.trans_le (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (low n) (half_pos rr).le))
  rw [dist_comm] at near'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add near' near).trans_eq (add_halves r))

#print axioms marks_off_lines
#print axioms paint_inside
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
