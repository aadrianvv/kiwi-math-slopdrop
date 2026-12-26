import KiwiLean.R033.InitialObservable

/-! Truncate a finite test to the interval forced by overlap, then rescale it to the unit interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def InitialObservable.clip (h : InitialObservable F) (a c : ℝ) (hc : c < 1) :
    InitialObservable F where
  read := fun z => (max a (min (a+(1-c)) (h.read z)) - a) / (1-c)
  length := h.length
  meas := by have := h.meas; fun_prop
  bounds := fun z => by
    refine ⟨div_nonneg (sub_nonneg.mpr (le_max_left ..)) (by linarith),
      div_le_one_of_le₀ (sub_le_iff_le_add'.mpr ?_) (by linarith)⟩
    exact max_le (by linarith) (min_le_left ..)
  same := fun x y e => by rw [h.same x y e]

theorem InitialObservable.clip_error (h : InitialObservable F) {a c : ℝ}
    (hc : c < 1) (ha : a ∈ Icc 0 c) (z : DyadicWorld F) {x : ℝ} (hx : x ∈ Icc 0 1)
    {U : Set (DyadicWorld F)} (hu : z ∈ U → x ∈ Icc a (a+(1-c))) :
    |x - (a + (1-c) * (h.clip a c hc).read z)| ≤
      |x - h.read z| + c * Uᶜ.indicator 1 z := by
  simp only [clip,mul_div_cancel₀ _ (sub_pos.mpr hc).ne',add_sub_cancel]
  have b := ha.1
  have d := ha.2
  obtain ⟨u,v⟩ := hx
  have l := neg_le_abs (x - h.read z)
  have r := le_abs_self (x - h.read z)
  by_cases hz : z ∈ U
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hz),mul_zero,add_zero]
    obtain ⟨i,j⟩ := hu hz
    apply abs_le.mpr
    constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith
  rw [indicator_of_mem (mem_compl hz),Pi.one_apply,mul_one]
  apply abs_le.mpr
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

#print axioms InitialObservable.clip_error
end KiwiLean.R033
