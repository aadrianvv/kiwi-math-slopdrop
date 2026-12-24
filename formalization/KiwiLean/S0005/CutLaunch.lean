import KiwiLean.S0005.CutLocal
import KiwiLean.S0005.CutRecurrence

/-! # Transferring a local cut event to shrinking initial intervals -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {a s : ℝ} {A : Set Curve}

def firstPart (W : ℝ → Ω → ℂ) (A : Set Curve) (D : ℝ) (i : ℕ) :=
  occurs W 0 (instant D i) A ∩
    {ω | ‖W (instant D i) ω‖^2 ∈ Icc (4*diskSize D i) (16*diskSize D i)}

theorem firstPart_past (m : MeasurableSet A) (D : ℝ) (i : ℕ) :
    Past W (instant D i) (firstPart W A D i) := by
  let s := instant D i
  let M := MeasurableSpace.comap (history W s) inferInstance
  have sm : 0 ≤ s := (instant_pos D i).le
  have point (u : Icc (0:ℝ) s) : Measurable[M] (W u) := by
    have e : W u = (fun ω => history W s ω u) := funext fun ω => (history_eval u.2 ω).symm
    rw [e]
    exact (measurable_pi_apply (X:=fun _ : ℝ => ℂ) _).comp (comap_measurable _)
  have l : window W 0 s ≤ M :=
    iSup_le fun x => iSup_le fun y => ((point x).sub (point y)).comap_le
  have atEnd : Measurable[M] (W s) := point ⟨s,sm,le_rfl⟩
  exact (l _ (occurs_meas sm m)).inter ((atEnd.norm.pow_const 2) measurableSet_Icc)

theorem end_size {ω : Ω} (hs : 0 < s) (z : W 0 ω = 0)
    (ap : 1 ≤ a) (b : ‖history (segment W 0 s) 1 ω 1‖ ∈ Icc (2*a) (4*a)) :
    ‖W s ω‖^2 ∈ Icc (4*(a^2*s)) (16*(a^2*s)) := by
  have e := seg_end W ω hs
  rw [z,sub_zero,sub_zero] at e
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hs.le]
  have lo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) b.1 2) hs.le
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b.2 2) hs.le
  constructor <;> linarith

theorem seg_zero (W : ℝ → Ω → ℂ) (s : ℝ) (ω : Ω) :
    history (segment W 0 s) 1 ω 0 = 0 := by
  simp [history,segment]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem launch (h : Brownian μ W) (ap : 1 ≤ a) (m : MeasurableSet A)
    (p : 0 < mass μ W A)
    (b : ∀ f ∈ A, Continuous f → f 0 = 0 → ‖f 1‖ ∈ Icc (2*a) (4*a)) :
    Starts μ W (firstPart W A (a^2)) (a^2) (mass μ W A) := by
  have d : 1 ≤ a^2 := by nlinarith
  refine ⟨d,p,firstPart_past m _ ,?_,fun _ _ hω => hω.2⟩
  intro i
  have lo := instant_pos (a^2) i
  have hi := (instant_mem d i).2
  rw [← occurs_mass h le_rfl lo hi m]
  apply le_of_eq
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.start,h.continuous] with ω z c
  apply propext
  exact ⟨fun x => ⟨x,end_size lo z ap
    (b _ x (seg_cont c le_rfl lo.le hi) (seg_zero ..))⟩,fun x => x.1⟩

#print axioms launch
end KiwiLean.S0005.Cut
