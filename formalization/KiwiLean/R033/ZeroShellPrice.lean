import KiwiLean.R033.PhysicalTerminalRatio
import KiwiLean.R033.EscapeGaussianWall
import Mathlib.Analysis.Normed.Group.Tannery

/-! Intersect a soft wall with a low constant cap. The extra survival
relative to zero tends to zero uniformly in the length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def zeroShellCap (F : FBM (1/2)) (h : ℕ) (L η δ : ℝ) :=
  physicalWall F h (escapeWindow h)
    (fun t => min δ (L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))))

theorem zero_shell_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {L η ε : ℝ} (lp : 0 ≤ L) (hp : 0 < η) (ep : 0 < ε) :
    ∃ J δ : ℝ, 0 ≤ J ∧ 0 < δ ∧ L * exp (-η * J) ≤ δ ∧
      ∀ {h : ℕ}, 2 ≤ h →
      let V := Measure.pi fun _ : Fin 3 => W
      V.real (zeroShellCap F h L η δ) ≤ (1+ε) * V.real (symmetricFourEvent F h 0 η) := by
  obtain ⟨C,_,pay⟩ := physical_shell_comparison
  let r := exp (-η)
  have rp : 0 < r := exp_pos _
  have ru : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
  let a := fun i : ℕ => L*r^i
  let b := fun j : ℕ => (L+1)*r^j
  let e := fun j i => min (b j) (a i)
  have an (i) : 0 ≤ a i := mul_nonneg lp (pow_nonneg rp.le _)
  have bp (j) : 0 < b j := mul_pos (by positivity) (pow_pos rp _)
  have en (j i) : 0 ≤ e j i := le_min (bp j).le (an i)
  have asu : Summable a := (summable_geometric_of_lt_one rp.le ru).mul_left L
  have sm : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le ru).const_mul (L+1)
  have lim : Tendsto (fun j => ∑' i, e j i) atTop (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (f:=e) (g:=fun _ => 0) asu
      (fun i => squeeze_zero (fun j => en j i) (fun _ => min_le_left ..) sm)
      (Eventually.of_forall fun j i => by
        rw [Real.norm_eq_abs,abs_of_nonneg (en j i)]
        exact min_le_right ..)
    simpa only [tsum_zero] using H
  have tail : Tendsto (fun j => exp (C*∑'i:ℕ,e j i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,mul_zero,exp_zero] using
      (Real.continuous_exp.tendsto _).comp (lim.const_mul C)
  obtain ⟨j,cheap⟩ := (tail.eventually_le_const (show 1 < 1+ε by linarith)).exists
  refine ⟨j,b j,by positivity,bp _,?_,?_⟩
  · rw [mul_comm (-η),Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg rp.le _)
  intro h wh V
  let s := log 2
  let c := log ((h:ℝ)+2)
  let f := fun t => min (b j) (L * exp (-η * min (t-s) (c-t)))
  have S : Summable (e j) := Summable.of_nonneg_of_le (en j) (fun _ => min_le_right ..) asu
  have major (t : ℝ) (ht : t ∈ escapeWindow h) :
      f t ≤ (0:ℝ)+e j (distanceZone t s)+e j (distanceZone t c) := by
    have l := mul_le_mul_of_nonneg_left (zone_wall_upper hp.le s t) lp
    have u := mul_le_mul_of_nonneg_left (zone_wall_upper hp.le c t) lp
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at l
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub] at u
    rw [zero_add]
    unfold f
    rcases le_total (t-s) (c-t) with q|q
    · rw [min_eq_left q]
      exact (min_le_min_left (b j) l).trans (le_add_of_nonneg_right (en j _))
    rw [min_eq_right q]
    exact (min_le_min_left (b j) u).trans (le_add_of_nonneg_left (en j _))
  have top := pay F W ind noise wh _ (escapeWindow_nonempty h) (escapeWindow_band h)
    f (fun _ => 0) (by unfold f; fun_prop) continuous_const (fun _ _ => le_rfl) s c
    (e j) (en j) S major
  have eq : symmetricFourEvent F h 0 η = physicalWall F h (escapeWindow h) (fun _ => 0) := by
    simp only [symmetricFourEvent,escapeWindow,zero_mul]
  rw [eq]
  exact top.trans (mul_le_mul_of_nonneg_right cheap measureReal_nonneg)

#print axioms zero_shell_price
end KiwiLean.R033
