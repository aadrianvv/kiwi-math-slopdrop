import KiwiLean.R404.MomentDomination

/-! # The separation predicate stabilizes at almost every tuple -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

theorem scale_ratio {γ : ℝ} (gp : 0 < γ) :
    Tendsto (fun i => scale γ i/meshRadius i) atTop (𝓝 γ) := by
  have inv : Tendsto (fun i => (meshRadius i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp mesh_big
  have upper : Tendsto (fun i => γ+(meshRadius i)⁻¹) atTop (𝓝 γ) := by
    simpa only [add_zero] using inv.const_add γ
  apply tendsto_const_nhds.squeeze upper
  · intro i
    exact (le_div_iff₀ (mesh_pos i)).mpr (Nat.lt_floor_add_one _).le
  intro i
  rw [div_le_iff₀ (mesh_pos i),add_mul,inv_mul_cancel₀ (mesh_pos i).ne']
  exact add_le_add (Nat.floor_le (mul_nonneg gp.le (mesh_pos i).le)) le_rfl

theorem scale_big {γ : ℝ} (gp : 0 < γ) : Tendsto (scale γ) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.lt_floor_add_one (γ*meshRadius i)).le)
    (mesh_big.const_mul_atTop gp)

theorem dist_limit {γ : ℝ} (gp : 0 < γ) {k : ℕ} (y : Tuple k) (a b : Fin k) :
    Tendsto (fun i => (latticeDist (points γ i y a) (points γ i y b):ℝ)/meshRadius i)
      atTop (𝓝 (γ*dist (y a) (y b))) := by
  have pair := ((tendsto_roundedCoordinates (y a)).dist
    (tendsto_roundedCoordinates (y b))).comp (scale_big gp)
  refine ((scale_ratio gp).mul pair).congr fun i => ?_
  dsimp only [Function.comp_apply,points,roundedCoordinates]
  rw [dist_scaledCoordinates (scale_pos γ i)]
  have s := scale_pos γ i
  have t := mesh_pos i
  field_simp

def clean {k : ℕ} (γ η : ℝ) (y : Tuple k) := ∀ a b, γ*dist (y a) (y b) ≠ η

theorem clean_scales (γ : ℝ) (k : ℕ) :
    ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ᵐ y : Tuple k, clean γ η y := by
  let A := fun (a b : Fin k) (η : ℝ) => {y : Tuple k | γ*dist (y a) (y b) = η}
  let bad := fun a b => {η : ℝ | 0 < MeasureTheory.volume (A a b η)}
  have count (a b : Fin k) : (bad a b).Countable := by
    have m (η : ℝ) : MeasurableSet (A a b η) := by
      exact measurableSet_eq_fun
        (measurable_const.mul ((measurable_pi_apply a).dist (measurable_pi_apply b))) measurable_const
    exact Measure.countable_meas_pos_of_disjoint_iUnion (μ:=MeasureTheory.volume) m
      (fun _ _ ne => disjoint_left.mpr fun _ l r => ne (Eq.trans (Eq.symm l) r))
  have small : (⋃ a, ⋃ b, bad a b).Countable := countable_iUnion fun a => countable_iUnion (count a)
  by_contra no
  have ev := not_frequently.mp no
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  have incl : Ioo (0:ℝ) r ⊆ ⋃ a, ⋃ b, bad a b := by
    intro η h
    by_contra miss
    apply sub (show η ∈ Metric.ball (0:ℝ) r ∩ Ioi 0 from ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h.1];exact h.2,h.1⟩)
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    have zero : MeasureTheory.volume (A a b η) = 0 := not_lt.mp
      (fun pos => miss (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,pos⟩⟩)) |>.antisymm bot_le
    exact (ae_iff.mpr (by simpa only [not_not] using zero))
  exact rp.not_ge (Cardinal.Real.Ioo_countable_iff.mp (small.mono incl))

theorem spacing_limit {γ η : ℝ} (gp : 0 < γ) (hp : 0 ≤ η) {k : ℕ} {y : Tuple k} (h : clean γ η y) :
    ∀ᶠ i in atTop, Pairwise (fun a b => ⌊η*meshRadius i⌋₊ <
      latticeDist (points γ i y a) (points γ i y b)) ↔
      Pairwise (fun a b => η < γ*dist (y a) (y b)) := by
  have aux (a b : Fin k) : ∀ᶠ i in atTop, ⌊η*meshRadius i⌋₊ <
      latticeDist (points γ i y a) (points γ i y b) ↔ η < γ*dist (y a) (y b) := by
    rcases (h a b).lt_or_gt with lo | hi
    · filter_upwards [(dist_limit gp y a b).eventually_lt_const lo] with i lt
      exact iff_of_false (Nat.not_lt.mpr (Nat.le_floor ((div_lt_iff₀ (mesh_pos i)).mp lt).le)) lo.not_gt
    filter_upwards [(dist_limit gp y a b).eventually_const_lt hi] with i lt
    exact iff_of_true ((Nat.floor_lt (mul_nonneg hp (mesh_pos i).le)).mpr ((lt_div_iff₀ (mesh_pos i)).mp lt)) hi
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (aux a)] with i all
  exact ⟨fun p a b ne => (all a b).mp (p ne),fun p a b ne => (all a b).mpr (p ne)⟩

#print axioms spacing_limit
#print axioms clean_scales
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
