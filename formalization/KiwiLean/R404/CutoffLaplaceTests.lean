import KiwiLean.R404.CutoffLaplace

/-! # Critical tests with one normalized count and a deterministic mask -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def laplaceValue (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) :=
  let R := meshRadius i
  transform ⌊γ*R⌋₊ (microRadius e R) B D (simultaneous S t i) (factor R)

def laplace (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) :=
  ENNReal.ofReal (laplaceValue e γ S B D t i)

theorem factor_pos (i : ℕ) : 0 < factor (meshRadius i) := by
  have p := mesh_pos i
  unfold factor
  positivity

theorem laplace_range (e γ : ℝ) (S : Finset Index) (B D : Finset Site) (t : ℝ) (i : ℕ) :
    laplaceValue e γ S B D t i ∈ Icc (0:ℝ) 1 := by
  let R := meshRadius i
  let r := ⌊γ*R⌋₊
  let n := microRadius e R
  let f := fun w => maskValue r B w (simultaneous S t i) (Real.exp (-factor R*(countCells r n D w:ℝ)))
  have int : Integrable f (siteLaw half) :=
    transform_int r n B D (measurable_simultaneous S t i) (factor_pos i).le
  have bd (w) : f w ∈ Icc (0:ℝ) 1 := by
    unfold f maskValue
    split
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (factor_pos i).le) (Nat.cast_nonneg _))⟩
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨integral_nonneg (fun w => (bd w).1),?_⟩
  change (∫ x, f x ∂siteLaw half) ≤ 1
  simpa using integral_mono int (integrable_const (1:ℝ)) (fun w => (bd w).2)

theorem laplace_mono (e γ : ℝ) (S : Finset Index) (B D : Finset Site) :
    MonotoneOn (laplace e γ S B D) (Ioo 0 1) := by
  intro t ht u hu le i
  have sub : simultaneous S t i ⊆ simultaneous S u i := by
    rw [test_preimage,test_preimage]
    exact preimage_mono (monotone_tests S ht hu le)
  apply ENNReal.ofReal_le_ofReal
  let R := meshRadius i
  let r := ⌊γ*R⌋₊
  let n := microRadius e R
  have int (v) := transform_int r n B D (measurable_simultaneous S v i) (factor_pos i).le
  refine integral_mono (int t) (int u) fun w => ?_
  dsimp only [maskValue]
  split
  · next h => rw [ite_eq_left (sub h)]
  split
  · exact (Real.exp_pos _).le
  exact le_rfl

theorem laplace_converges {M : ℕ} {e γ : ℝ} {S : Finset Index} {B D : Finset Site}
    {t : ℝ} (sub : D ⊆ labels M) {p : ℝ≥0∞}
    (conv : Tendsto (laplace e γ S B D t) atTop (𝓝 p)) :
    ∃ z, Tendsto (registered M e γ S t B D ∅) atTop (𝓝 z) := by
  have fin : p ≤ 1 := le_of_tendsto conv (Eventually.of_forall fun i =>
    (ENNReal.ofReal_le_ofReal (laplace_range e γ S B D t i).2).trans_eq ENNReal.ofReal_one)
  have limit : Tendsto (laplaceValue e γ S B D t) atTop (𝓝 p.toReal) :=
    ((ENNReal.tendsto_toReal (fin.trans_lt ENNReal.one_lt_top).ne).comp conv).congr
      (fun i => ENNReal.toReal_ofReal (laplace_range e γ S B D t i).1)
  have err : Tendsto (fun i => 2 * factor (meshRadius i)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (factor_small.comp mesh_big).const_mul (2:ℝ)
  have left : Tendsto (fun i => laplaceValue e γ S B D t i - 2*factor (meshRadius i))
      atTop (𝓝 p.toReal) := by simpa only [sub_zero] using limit.sub err
  have price : ∀ᶠ i in atTop, laplaceValue e γ S B D t i - 2*factor (meshRadius i) ≤
      registered M e γ S t B D ∅ i ∧
      registered M e γ S t B D ∅ i ≤ laplaceValue e γ S B D t i := by
    filter_upwards [mesh_big.eventually rate_approx] with i h
    simp only [registered,void_eq _ _ _ _ sub (measurable_simultaneous S t i)]
    exact transform_approx h _ _ B D (measurable_simultaneous S t i)
  exact ⟨_,left.squeeze' limit (price.mono fun _ h => h.1) (price.mono fun _ h => h.2)⟩

#print axioms laplace_converges
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
