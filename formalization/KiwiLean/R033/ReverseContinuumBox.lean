import KiwiLean.R033.ReverseEnvelope
import KiwiLean.R033.ReverseCommonClock
import KiwiLean.R033.ContinuumMargin
import KiwiLean.R033.WindowPositiveBridge

/-! A common measurable subset and superset of every admissible section
for a good reversed suffix. The ratio is uniform in the window and wall.
All inequalities here are on the full half-line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss

def reverseSection {a b : ℝ} (Q : PathLaw (windowKernel a b)) (f y : ℝ → ℝ) : Set Q.Ω :=
  {w | ∀ t, t ≤ log b → Q.X t w + y t ≤ f t}

theorem reverse_continuum_box (F : FBM.{0} (1/2)) {J D : ℝ} (jp : 0 ≤ J) (dp : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
    ∀ (Q : PathLaw (windowKernel a b)) (f : ℝ → ℝ), Continuous f →
    (∀ t ∈ Icc (log a) (log b), 0 ≤ f t) →
    ∃ E W : Set Q.Ω, MeasurableSet E ∧ MeasurableSet W ∧
      0 < Q.μ.real W ∧ r * Q.μ.real W ≤ Q.μ.real E ∧
      ∀ y, goodReverseSuffix (log a) (log b) J D (1/2) f y →
        E ⊆ reverseSection Q f y ∧ reverseSection Q f y ⊆ W := by
  obtain ⟨G⟩ := path_exists continuous_stationary_reference
  obtain ⟨r,rp,price⟩ := reverse_envelope_price F G jp dp
  refine ⟨r,rp,?_⟩
  intro a b ha hw Q f cf fp
  have ab : a < b := by linarith only [ha,hw]
  have hb := ha.trans ab
  let S := Icc (log a) (log b)
  let U := Icc (log a-J) (log a)
  let V := Iic (log a-J)
  have ns : S.Nonempty := nonempty_Icc.mpr (log_le_log ha ab.le)
  have nu : U.Nonempty := nonempty_Icc.mpr (sub_le_self _ jp)
  have nv : V.Nonempty := nonempty_Iic
  let e := reverseEnvelope D (log a)
  have ce : Continuous e := by unfold e reverseEnvelope; fun_prop
  have cv : Continuous (exteriorWall (log a)) := by unfold exteriorWall; fun_prop
  let W := below Q.X S (f + e)
  let E := below Q.X S (f - e) ∩
    (below Q.X U (fun _ => -D) ∩ below Q.X V (exteriorWall (log a)))
  have band (t) (ht : t ∈ S) : a ≤ exp t ∧ exp t ≤ b :=
    ⟨(log_le_iff_le_exp ha).mp ht.1,(le_log_iff_exp_le hb).mp ht.2⟩
  refine ⟨E,W,(light_window_below_meas Q S ns (cf.sub ce)).inter
    ((light_window_below_meas Q U nu continuous_const).inter
      (light_window_below_meas Q V nv cv)),light_window_below_meas Q S ns (cf.add ce),?_,?_,?_⟩
  · exact physical_window_mass_pos ha ab Q S band _ (fun t ht =>
      add_nonneg (fp t ht) (mul_nonneg dp (exp_pos _).le))
  · let := ns.to_subtype
    let := nu.to_subtype
    let := nv.to_subtype
    obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq S
    obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq U
    obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq V
    unfold E W
    rw [below_in_dense_tests Q S x hx _ (cf.add ce),below_in_dense_tests Q S x hx _ (cf.sub ce),
      below_in_dense_tests Q U z hz (fun _ => -D) continuous_const,below_in_dense_tests Q V d hd _ cv]
    exact price ha hw Q (fun i => x i) (fun i => f (x i)) (fun i => z i) (fun i => d i)
      (fun i => band _ (x i).2) (fun i => fp _ (x i).2) (fun i => (z i).2) (fun i => (d i).2)
  · intro y good
    constructor
    · intro w hw t ht
      by_cases far : t ≤ log a-J
      · have out : Q.X t w ≤ exp ((t-log a)/2) := hw.2.2 t far
        linarith only [out,good.2.2 t far]
      by_cases mid : t ≤ log a
      · have neg : Q.X t w ≤ -D := hw.2.1 t ⟨le_of_not_ge far,mid⟩
        linarith only [neg,good.2.1 t ⟨le_of_not_ge far,mid⟩]
      have h : t ∈ S := ⟨le_of_not_ge mid,ht⟩
      have yy : y t ≤ e t := (le_abs_self _).trans (good.1 t h)
      exact add_le_of_le_sub_right ((hw.1 t h).trans (sub_le_sub_left yy _))
    · intro w hw t ht
      have yy : -y t ≤ e t := (neg_le_abs _).trans (good.1 t ht)
      change Q.X t w ≤ f t + e t
      linarith only [hw t ht.2,yy]

#print axioms reverse_continuum_box
end KiwiLean.R033
