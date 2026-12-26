import KiwiLean.S0009.PairSpacing
import KiwiLean.S0009.KilledResidual

/-! A killed excursion making a high forward peak is very unlikely
also to make a substantial peak more than two units below the
starting point. Coarsening only the low candidate is enough. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def Threat (V : Tilt) (x : ℝ) (a : ℤ) (N : ℕ) :=
  {w | ∃ z ∈ segment a N, z*V.speed ≤ -2 ∧ x/2 ≤ V.height w z}

lemma separated_corr {a z : ℤ} (l : 3 ≤ a*V.speed) (u : z*V.speed ≤ -2) :
    V.corr (z-a) ≤ 2/9 := by
  have B : 5 ≤ V.dist (z-a) := by
    unfold dist
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs ((z:ℝ)-a)) V.speed_pos.le]
  apply (V.corr_small _).trans
  apply (exp_le_exp.mpr (show -(V.dist (z-a))/2 ≤ -(5/4+5/4) by linarith)).trans
  rw [exp_neg,←one_div,exp_add,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [add_one_le_exp (5/4:ℝ)]

lemma joint_threat {x : ℝ} (p : 128 ≤ x) {a z : ℤ} (l : 3 ≤ a*V.speed)
    (u : z*V.speed ≤ -2) :
    V.experiment.real (V.joint a z x (3*x/8)) ≤ exp (2-9*x/8) := by
  have e : z ≠ a := by rintro rfl;linarith
  apply (V.killed_joint e (by linarith : 0 < x+3*x/8)).trans
  have H := V.corr_pos (z-a)
  rw [exp_le_exp,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (V.separated_corr l u)
    (by linarith : 0 ≤ 9*x/8 - 2)]

lemma short_threat {x : ℝ} (p : 128 ≤ x) {a : ℤ} (l : 3 ≤ a*V.speed)
    (z : ℤ) {N : ℕ} (u : 512*(N*V.speed)*(x/2) ≤ 1) :
    V.experiment.real ({w | x ≤ V.height w a} ∩ V.Threat x z N) ≤ 33*exp (2-9*x/8) := by
  by_cases q : z*V.speed ≤ -2
  case neg =>
    have E : V.Threat x z N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro w ⟨i,hi,t,_⟩
      exact q ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hi.1) V.speed_pos.le).trans t)
    rw [E,inter_empty,measureReal_empty]
    positivity
  have H := V.reach_killed.miss (fun i => (V.corr_pos i).le)
    (x := x/2) (d := x/8) (j := 0) (by linarith) (by linarith) zero_le_one
    (N := N) (a := z) (fun _ _ => pow_le_one₀ V.rp.le V.ru.le)
    (by simpa only [pow_zero,mul_one] using u)
  rw [show 2-x/2-5*(x/8)-6*↑(0:ℕ) = 2-9*x/8 by push_cast;ring,
    show threshold (x/2) (x/8) 0 = 3*x/8 by unfold threshold;ring] at H
  have B : {w | x ≤ V.height w a} ∩ V.Threat x z N ⊆
      V.joint a z x (3*x/8) ∪ V.Miss (x/2) (3*x/8) z N := by
    rintro w ⟨hw,i,hi,_,g⟩
    exact (le_or_gt (3*x/8) (V.height w z)).imp (fun d => ⟨hw,d⟩) (fun d => ⟨⟨i,hi,g⟩,d⟩)
  apply (measureReal_mono B).trans
  apply (measureReal_union_le _ _).trans
  linarith [V.joint_threat p l q]

lemma threat_bound {x : ℝ} (p : 128 ≤ x) {a : ℤ} (l : 3 ≤ a*V.speed)
    {N : ℕ} (b : N*V.speed ≤ 4*x+1) :
    V.experiment.real ({w | x ≤ V.height w a} ∩ V.Threat x (-↑N) N) ≤
      2048*x^2*(33*exp (2-9*x/8)) := by
  obtain ⟨t,d,_,q,k,m⟩ := block_scale (V := V) N (show 0 < x/2 by linarith)
  have U : (t:ℝ) ≤ 2048*x^2 := by
    linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ x by linarith),sq_nonneg (x-1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right U (by positivity))
  apply child_measure t (fun i => {w | x ≤ V.height w a} ∩
    V.Threat x (child (-↑N) N d i) d)
  · exact fun _ _ => V.short_threat p l _ k
  rintro w ⟨hw,z,hz,g,e⟩
  obtain ⟨i,hi,h⟩ := child_cover q hz
  exact ⟨i,hi,hw,z,h,g,e⟩

end Tilt
end KiwiLean.S0009
