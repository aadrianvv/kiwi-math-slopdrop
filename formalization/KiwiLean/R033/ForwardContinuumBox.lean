import KiwiLean.R033.ForwardPrefixPrice
import KiwiLean.R033.ContinuumMargin
import KiwiLean.R033.WindowPositiveBridge

/-! A common measurable subset and superset for forward suffix
observations. The large set contains zero survival on the full
prefix. The relative mass is uniform in the degree and barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss

theorem forward_continuum_box (F : FBM.{0} (1/2)) {J D : ℝ} (_jp : 0 ≤ J) (dp : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
      ∀ (Q : PathLaw (windowKernel a b)) (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      ∃ E W : Set Q.Ω, MeasurableSet E ∧ MeasurableSet W ∧
        0 < Q.μ.real W ∧ r * Q.μ.real W ≤ Q.μ.real E ∧
        {w | ∀ t ∈ Icc (log a) (log b), Q.X t w ≤ 0} ⊆ W ∧
        ∀ y, goodSuffix (log a) (log b) J D (1/2) f y →
          E ⊆ {w | ∀ t, log a ≤ t → Q.X t w + y t ≤ f t} ∧
          {w | ∀ t ∈ Icc (log a) (log b), Q.X t w + y t ≤ f t} ⊆ W := by
  obtain ⟨L,C,_,cn,fit⟩ :=
    common_clock_feasible (J:=J) dp (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨r,rp,price⟩ := forward_prefix_price F L cn dp
  refine ⟨r,rp,?_⟩
  intro a b ha hw Q f cf fp
  have ab : a < b := by linarith only [ha,hw]
  have hb := ha.trans ab
  let S := Icc (log a) (log b)
  let U := Ici (log b-L)
  have ns : S.Nonempty := nonempty_Icc.mpr (log_le_log ha ab.le)
  have nu : U.Nonempty := nonempty_Ici
  let e := reverseEnvelope D (log b)
  let d := prefixCoat D (1/2) (log b)
  let g := forwardCap (log b) C
  have ce : Continuous e := by unfold e reverseEnvelope; fun_prop
  have cd : Continuous d := by unfold d prefixCoat; fun_prop
  have cg : Continuous g := by unfold g forwardCap; fun_prop
  let W := below Q.X S (f + e)
  let E := below Q.X S (f - d) ∩ below Q.X U g
  have band (t) (ht : t ∈ S) : a ≤ exp t ∧ exp t ≤ b :=
    ⟨(log_le_iff_le_exp ha).mp ht.1,(le_log_iff_exp_le hb).mp ht.2⟩
  have wn (t : ℝ) : 0 ≤ f t + e t := add_nonneg (fp t) (mul_nonneg dp (exp_pos _).le)
  refine ⟨E,W,(light_window_below_meas Q S ns (cf.sub cd)).inter
    (light_window_below_meas Q U nu cg),light_window_below_meas Q S ns (cf.add ce),
    physical_window_mass_pos ha ab Q S band _ (fun t _ => wn t),?_,
    fun _ pass t ht => (pass t ht).trans (wn t),?_⟩
  · let := ns.to_subtype
    let := nu.to_subtype
    obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq S
    obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq U
    unfold E W
    rw [below_in_dense_tests Q S x hx _ (cf.add ce),below_in_dense_tests Q S x hx _ (cf.sub cd),
      below_in_dense_tests Q U z hz _ cg]
    exact price ha hw Q (fun i => x i) (fun i => f (x i)) (fun i => z i)
      (fun i => band _ (x i).2) (fun i => fp _) (fun i => (z i).2)
  intro y good
  constructor
  · intro w hw
    exact fit f (fun t => Q.X t w) y (fun t _ => fp t) ⟨hw.1,hw.2⟩ good
  intro w hw t ht
  have yy : -y t ≤ e t := (neg_le_abs _).trans (good.1 t ht)
  change Q.X t w ≤ f t + e t
  linarith only [hw t ht,yy]

#print axioms forward_continuum_box
end KiwiLean.R033
