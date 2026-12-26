import KiwiLean.R033.SignedFreshFloor

/-! A good suffix can always be completed to a path having a strictly
negative direct margin, even after allowance for the reflected path of
a second, independent sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def signedMargin : Set C(ℝ,ℝ) :=
  {v | ∀ w : ℝ, 0 ≤ w → (1+w)*v w ≤ -(1/2) ∧ (1+w)*terminalReflect 2 v w ≤ 1/4}

theorem signedMargin_closed : IsClosed signedMargin := by
  simp only [signedMargin,ofPred_forall,ofPred_and]
  refine isClosed_iInter fun w => isClosed_iInter fun _ =>
    IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
  have h : Continuous (terminalReflect 2) := signedSide_cont true
  exact isClosed_le (by fun_prop) continuous_const

theorem fresh_signed_margin (F : FBM.{0} (1/2)) {J D : ℝ} {y : C(ℝ,ℝ)}
    (hy : y ∈ laplaceDomain)
    (good : y ∈ localGoodPaths (reverseClock 0 1) 0 J D (fun _ => 0)) :
    0 < F.μ.real {z | freshSigned F z + laplaceDecode y ∈ signedMargin} := by
  let v := laplaceDecode y
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((signed_direct_margin hy good).and
    (signed_reflected_decay (laplaceDecode_mem y)))
  obtain ⟨M,⟨mp,am⟩,floor⟩ := (((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop A)).and (fresh_signed_floor F)).exists
  obtain ⟨c,hc⟩ := (isCompact_Icc.image v.continuous : IsCompact (v '' Icc 0 M)).bddAbove
  obtain ⟨d,hd⟩ := (isCompact_Icc.image (terminalReflect 2 v).continuous :
    IsCompact (terminalReflect 2 v '' Icc 0 M)).bddAbove
  let C := max 0 (max (c+1) (d+1))
  have lc : c+1 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have ld : d+1 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine (floor C (le_max_left ..)).trans_le (measureReal_mono ?_)
  rintro z ⟨low,tail⟩ w wp
  change (1+w)*signedSide false (freshSigned F z + v) w ≤ -(1/2) ∧
    (1+w)*signedSide true (freshSigned F z + v) w ≤ 1/4
  simp only [signedSide_add,ContinuousMap.add_apply]
  rcases le_total w M with wm|wm
  · have h (b) (bound : signedSide b v w + 1 ≤ C) :
        (1+w)*(signedSide b (freshSigned F z) w + signedSide b v w) ≤ -1 := by
      have u := low b w ⟨wp,wm⟩
      exact (mul_le_mul_of_nonneg_left (by linarith only [u,bound] :
        signedSide b (freshSigned F z) w + signedSide b v w ≤ -1)
        (by positivity : 0 ≤ 1+w)).trans (by linarith only [wp])
    exact ⟨(h false ((add_le_add_left (hc ⟨w,⟨wp,wm⟩,rfl⟩) _).trans lc)).trans (by norm_num),
      (h true ((add_le_add_left (hd ⟨w,⟨wp,wm⟩,rfl⟩) _).trans ld)).trans (by norm_num)⟩
  obtain ⟨lo,hi⟩ := hA w (am.trans wm)
  change (1+w)*signedSide false v w ≤ -1 at lo
  change (1+w)*signedSide true v w ≤ 1/8 at hi
  rw [mul_add,mul_add]
  exact ⟨(add_le_add (tail false w wm) lo).trans (by norm_num),
    (add_le_add (tail true w wm) hi).trans (by norm_num)⟩

#print axioms fresh_signed_margin
end KiwiLean.R033
