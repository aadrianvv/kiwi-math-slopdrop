import KiwiLean.R404.RingRoughRasterBracket

/-! Squeeze the normalized two-mesh comparison directly between
the hard and easy prices. The intermediate raster may have arbitrary
boundary behaviour as a function of padding. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem raster_compare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {k : ℕ} {e γ ρ δ η t u ε : ℝ} {S : Finset Index} {B : Finset Site} {y : Tuple k}
    {T : S → PixelTest} (ep : 0 < ε) (bracket : Bracket S t u T)
    (gp : 0 < γ) (pos : 0 < ρ) (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (cond : eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n))
    (floor : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Bridge.mass (tupleRings γ ρ η y n))
    (clear : ∀ i, rasterClear γ δ B y (T i))
    (read : ∀ i pair, eventCauchy μ (fun n => G n ⁻¹' rasterSignal γ δ B y (T i) pair n))
    (span : ∀ σ j, eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n)) :
    ∀ᶠ ij : ℕ × ℕ in atTop,
      ringCount e γ ρ δ η S B y t ij.1 ≤ ringCount e γ ρ δ η S B y u ij.2 + ε := by
  obtain ⟨m,base⟩ := eventCauchy_has_mass μ cond
  let D := fun n => tupleRings γ ρ η y n
  let ν := fun n (A : Set Config) => μ.real (G n ⁻¹' (D n ∩ A))
  let mean := fun n (P : (Fin k → Bool) → Set Config) =>
    (1/2:ℝ)^k * (∑ σ, ν n (P σ)) / Bridge.mass (D n)
  have mono (n) : Monotone (mean n) := by
    intro P Q sub
    apply div_le_div_of_nonneg_right _ (Bridge.mass_nn _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun σ _ => measureReal_mono
      (preimage_mono (inter_subset_inter Subset.rfl (sub σ)))
  have eq (p : ℝ) : ∀ᶠ n in atTop, ringCount e γ ρ δ η S B y p n =
      mean n (fun σ => paintedCount e γ δ S B y p σ n) := by
    filter_upwards [tuple_average gp pos dist η e δ S B p] with n cost
    change jointCount e γ ρ δ η S B y p n / Bridge.mass (D n) = _
    rw [cost]
    unfold mean
    congr 2
    exact Finset.sum_congr rfl fun σ _ => ((law n).measureReal_preimage
      ((tuple_ring_measurable ..).inter (painted_count_measurable ..)).nullMeasurableSet).symm
  have den : Tendsto (fun n => Bridge.mass (D n)) atTop (𝓝 m) :=
    base.congr fun n => (law n).measureReal_preimage (tuple_ring_measurable ..).nullMeasurableSet
  obtain ⟨c,cp,low⟩ := floor
  have mp : 0 < m := cp.trans_le (ge_of_tendsto den low)
  choose v price using raster_pattern μ (G:=G) cond clear read span
  have num := (tendsto_finsetSum Finset.univ (fun σ _ => price σ)).const_mul ((1/2:ℝ)^k)
  let A := fun n => mean n (fun σ => rasterCount e γ δ T B y σ n)
  have lim : Tendsto A atTop (𝓝 (((1/2:ℝ)^k * ∑ σ, v σ) / m)) := num.div den mp.ne'
  have near := Metric.tendsto_nhds.mp lim _ (half_pos ep)
  have bound : ∀ᶠ n in atTop, ringCount e γ ρ δ η S B y t n ≤ A n ∧
      A n ≤ ringCount e γ ρ δ η S B y u n := by
    filter_upwards [eq t,eq u,bracket_count bracket e γ δ B y] with n l r shell
    rw [l,r]
    exact ⟨mono n (fun σ => (shell σ).1),mono n (fun σ => (shell σ).2)⟩
  filter_upwards [left_mesh.eventually near,right_mesh.eventually near,
    left_mesh.eventually bound,right_mesh.eventually bound] with ij a b lo hi
  rw [Real.dist_eq,abs_lt] at a b
  apply lo.1.trans
  apply le_trans _ (add_le_add_left hi.2 ε)
  linarith only [a.2,b.1]

#print axioms raster_compare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
