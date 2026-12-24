import KiwiLean.R404.CutoffOccupied

/-! # Critical quadrature indexed by a fixed finite set of cells -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def integralTest (M r n : ℕ) (E : Set Config) (q : Bias) :=
  ∫ w, ∑ B ∈ (labels M).powerset,
    maskValue r B w E (productWeight (labels M) B (voidProb q (candidates r n w))) ∂siteLaw half

theorem integral_eq (M r n : ℕ) {E : Set Config} (me : MeasurableSet E) (q : Bias) :
    integralTest M r n E q =
      ((siteLaw half).prod (siteLaw q)).real (coarse (whole M r) n r ⁻¹' E) := by
  have m := coarse_meas (whole M r) n r me
  rw [measureReal_def,Measure.prod_apply m,← integral_toReal
    (measurable_measure_prodMk_left m).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  exact integral_congr_ae (Eventually.of_forall fun w => (occupied_sum M r n w E q).symm)

def quadrature (M : ℕ) (e γ : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) : ℝ≥0∞ :=
  let R := meshRadius i
  ENNReal.ofReal (integralTest M ⌊γ*R⌋₊ (microRadius e R) (simultaneous S t i) (fire R))

theorem quadrature_eq (L e γ : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) :
    quadrature ⌈L/γ⌉₊ e γ S t i = coarseProb (cover L γ i) e γ S t i := by
  simp only [quadrature,integral_eq _ _ _ (measurable_simultaneous S t i),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

def CellTests (e : ℝ) : Prop :=
  ∀ (S : Finset Index) (t u : ℚ), 0 < t → t < u → u < 1 →
    ∀ᶠ L : ℝ in atTop, ∃ᶠ γ in 𝓝[>] (0:ℝ),
      limsup (quadrature ⌈L/γ⌉₊ e γ S t) atTop ≤ liminf (quadrature ⌈L/γ⌉₊ e γ S u) atTop

theorem cell_limit {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e : ℝ} (ep : 0 < e) (input : CellTests e) :
    ∃ v, Tendsto (law selected e) atTop (𝓝 v) := by
  apply weak_of_tests
  intro S t u tp tu u1
  change limsup (actual e S t) atTop ≤ liminf (actual e S u) atTop
  obtain ⟨y,ty,yu⟩ := exists_between tu
  have tp' : (0:ℝ) < t := by exact_mod_cast tp
  have ty' : (t:ℝ) < y := by exact_mod_cast ty
  have y1 : (y:ℝ) < 1 := by exact_mod_cast yu.trans u1
  obtain ⟨L,tests,lo,hi,lp⟩ := ((input S y u (tp.trans ty) yu u1).and
    ((touch_cover S t).and ((touch_cover S u).and (eventually_gt_atTop 0)))).exists
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos fin
  let δ : ℝ≥0∞ := (ε:ℝ≥0∞)/2
  have dp' : 0 < δ := ENNReal.half_pos (by positivity)
  have dn : δ ≠ ∞ := by unfold δ;finiteness
  have cp : 0 < ((2*L+3)*3)^2 := by positivity
  obtain ⟨γ,cmp,small,gp,g1⟩ := (tests.and_eventually
    ((coarse_upper dp order ep cp S tp' ty' y1 (ENNReal.toReal_pos dp'.ne' dn)).and
      ((show ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 < γ from self_mem_nhdsWithin).and
        ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)))).exists
  have upper : limsup (quadrature ⌈L/γ⌉₊ e γ S y) atTop < liminf (actual e S u) atTop + δ :=
    (cmp.trans (liminf_le_liminf (Eventually.of_forall fun i =>
      (quadrature_eq _ _ _ _ _ _).le.trans (coarse_lower e γ (hi γ gp i))))).trans_lt
        (ENNReal.lt_add_right fin.ne dp'.ne')
  refine limsup_le_of_le (h:=?_)
  filter_upwards [small,cover_size lp gp g1,eventually_lt_of_limsup_lt upper] with i cost size bound
  have le := cost _ (lo γ gp i) size
  rw [← quadrature_eq,ENNReal.ofReal_toReal dn] at le
  refine le.trans ((add_le_add bound.le le_rfl).trans_eq ?_)
  rw [add_assoc,show δ+δ=ε by exact ENNReal.add_halves _]

theorem snapshot_of_cells {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), CellTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  exact snapshot dp order selected_meas selected_covers
    ((input.and_eventually self_mem_nhdsWithin).mono fun _ h => cell_limit dp order h.2 h.1)

#print axioms snapshot_of_cells
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
