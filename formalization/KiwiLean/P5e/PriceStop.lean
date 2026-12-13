import KiwiLean.P5e.PriceKill
import KiwiLean.P5e.RestartDCone

/-! Compact localization of a positive exterior price on the actual
continuous path. The stopping clock is truncated at time one. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Filter KiwiLean.P5d RestartD
open scoped NNReal ENNReal Topology Classical
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : VectorD d →L[ℝ] E) (v : E) (f : E → ℝ)

def path (x : Path d) (t : ℝ) := project T t x - v

def danger (n : ℕ) := {y : VectorD d | ¬safe f n (T y - v)}

def clock (n : ℕ) (x : Path d) :=
  (min (hit (danger T v f n) x) 1).toReal

theorem path_cont (x : Path d) : Continuous (path T v x) :=
  (T.continuous.comp (x.continuous.comp continuous_real_toNNReal)).sub continuous_const

theorem danger_closed (hf : Continuous f) (n : ℕ) : IsClosed (danger T v f n) := by
  refine IsOpen.isClosed_compl (s := {y : VectorD d | safe f n (T y - v)}) ?_
  have h := T.continuous.sub (continuous_const (y := v))
  exact (isOpen_lt continuous_const (hf.comp h)).inter (isOpen_lt h.norm continuous_const)

theorem clock_lt {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : Path d) :
    t < clock T v f n x ↔ ENNReal.ofReal t < hit (danger T v f n) x ∧ t < 1 := by
  have hh : min (hit (danger T v f n) x) 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  rw [clock,← ENNReal.ofReal_lt_iff_lt_toReal ht hh,lt_min_iff,
    ENNReal.ofReal_lt_one]

theorem clock_exhaust (hf : Continuous f) (x : Path d) :
    Exhaust f (path T v x) (fun n ↦ clock T v f n x) := by
  refine ⟨fun n ↦ ⟨ENNReal.toReal_nonneg,?_⟩,?_,?_⟩
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _)).trans_eq ENNReal.toReal_one
  · intro n t ht
    by_contra hy
    exact ((clock_lt T v f ht.1 n x).mp ht.2).1.not_ge
      (hit_le (F := danger T v f n) (x := x) (t := t.toNNReal) hy)
  · intro n hn
    have hh : hit (danger T v f n) x < 1 := by
      by_contra! h
      rw [clock,min_eq_right h,ENNReal.toReal_one] at hn
      exact lt_irrefl _ hn
    have hz := hit_mem (danger_closed T v f hf n) (ne_top_of_lt hh)
    unfold clock path project
    rw [min_eq_left hh.le,ENNReal.toNNReal_toReal_eq]
    exact hz

theorem clock_meas (hf : Continuous f) (n : ℕ) : Measurable (clock T v f n) :=
  ((hit_stop (danger_closed T v f hf n)).meas.min measurable_const).ennreal_toReal

variable [MeasurableSpace E] [BorelSpace E]

theorem path_meas (t : ℝ) : Measurable (fun x ↦ path T v x t) :=
  ((T.continuous.comp (continuous_eval_const t.toNNReal)).sub (continuous_const (y := v))).measurable

theorem at_clock_meas (hf : Continuous f) (n : ℕ) :
    Measurable (fun x ↦ path T v x (clock T v f n x)) :=
  by
    have hh : Continuous (fun z : Path d × ℝ≥0 ↦ z.1 z.2) := by fun_prop
    exact ((T.continuous.sub (continuous_const (y := v))).measurable.comp hh.measurable).comp
      (measurable_id.prodMk (continuous_real_toNNReal.measurable.comp (clock_meas T v f hf n)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem active_known (hf : Continuous f) (n : ℕ) (δ : ℝ) (N i : ℕ) :
    Known (tick N i).toNNReal (active δ (clock T v f n) (path T v) N i) := by
  have ht : 0 ≤ tick N i := by unfold tick; positivity
  have hl : Monotone (tick N) := fun _ _ h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have he (j : ℕ) : Continuous (fun x ↦ path T v x (tick N j)) :=
    (T.continuous.comp (continuous_eval_const _)).sub continuous_const
  refine ⟨?_,fun x y hxy ↦ ?_⟩
  · have hm (j : ℕ) : MeasurableSet {x | ‖jump (path T v x) N j‖ ≤ δ} :=
      (isClosed_le ((he (j+1)).sub (he j)).norm continuous_const).measurableSet
    simp only [active,live,ofPred_and,ofPred_forall]
    exact (measurableSet_lt measurable_const (clock_meas T v f hf n)).inter
      (MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter (fun _ ↦ hm j)))
  · have ha : tick N i < clock T v f n x ↔ tick N i < clock T v f n y := by
      rw [clock_lt T v f ht,clock_lt T v f ht]
      exact and_congr (((hit_stop (danger_closed T v f hf n)).survival
        (tick N i).toNNReal).2 x y hxy) Iff.rfl
    have ha' (j : ℕ) (hj : j ≤ i) : path T v x (tick N j) = path T v y (tick N j) := by
      unfold path project
      rw [hxy _ (Real.toNNReal_mono (hl hj))]
    refine and_congr ha (forall_congr' (fun j ↦ forall_congr' (fun hj ↦ ?_)))
    rw [jump,jump,ha' _ (Nat.succ_le_of_lt hj),ha' j (Nat.le_of_lt hj)]

#print axioms clock_exhaust
#print axioms active_known
end
end KiwiLean.P5e.Cone.Mesh
