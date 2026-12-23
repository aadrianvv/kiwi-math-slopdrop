import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
# An elementary square crossing lemma from a logarithmic lift

The sides are understood at parameters 0 and 1. Paths are extended
constantly before and after the unit interval. If their difference
never vanishes then its continuous logarithm has one angular branch
on the bottom, left and top sides, which is impossible on the right.
-/

namespace KiwiLean.R404.SquareDuality

open Set Filter Metric Real
open scoped Topology
noncomputable section

namespace Banks

theorem stay {f : ℝ → ℝ} (cont : Continuous f) (initial : f 0 ∈ Ioo (-π) π)
    (avoids : ∀ s, f s ≠ -π ∧ f s ≠ π) (t : ℝ) : f t ∈ Ioo (-π) π := by
  constructor
  · by_contra! h
    obtain ⟨s,eq⟩ := intermediate_value_univ t 0 cont (show -π ∈ Icc _ _ from ⟨h,initial.1.le⟩)
    exact (avoids s).1 eq
  · by_contra! h
    obtain ⟨s,eq⟩ := intermediate_value_univ 0 t cont (show π ∈ Icc _ _ from ⟨initial.2.le,h⟩)
    exact (avoids s).2 eq

theorem angle_obstruction {f : ℝ × ℝ → ℝ} (cont : Continuous f)
    (left : ∀ t, 0 < cos (f (0,t))) (right : ∀ t, cos (f (1,t)) < 0)
    (bottom : ∀ t, sin (f (t,0)) < 0) (top : ∀ t, 0 < sin (f (t,1))) : False := by
  obtain ⟨n,⟨near,above⟩,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos (f (0,0)) (-π)
  let g := fun p => f p - n • (2*π)
  have gc : Continuous g := cont.sub continuous_const
  have bot (t : ℝ) : sin (g (t,0)) < 0 := by
    unfold g;rw [sin_periodic.sub_zsmul_eq];exact bottom t
  have high (t : ℝ) : 0 < sin (g (t,1)) := by
    unfold g;rw [sin_periodic.sub_zsmul_eq];exact top t
  have lhs (t : ℝ) : 0 < cos (g (0,t)) := by
    unfold g;rw [cos_periodic.sub_zsmul_eq];exact left t
  have rhs (t : ℝ) : cos (g (1,t)) < 0 := by
    unfold g;rw [cos_periodic.sub_zsmul_eq];exact right t
  have base : g (0,0) ∈ Ioo (-π) π := by
    refine ⟨near,lt_of_le_of_ne (by unfold g;linarith only [above]) ?_⟩
    intro eq
    simpa [eq] using bot 0
  have lower := stay (gc.comp (continuous_id.prodMk continuous_const)) base
    (by intro t;constructor <;> intro eq <;> change g (t,0) = _ at eq <;> simpa [eq] using bot t) 1
  have mid := stay (gc.comp (continuous_const.prodMk continuous_id)) base
    (by intro t;constructor <;> intro eq <;> change g (0,t) = _ at eq <;>
      have a := lhs t <;> rw [eq] at a <;> norm_num at a) 1
  change g (0,1) ∈ Ioo (-π) π at mid
  change g (1,0) ∈ Ioo (-π) π at lower
  have upper := stay (gc.comp (continuous_id.prodMk continuous_const)) mid
    (by intro t;constructor <;> intro eq <;> change g (t,1) = _ at eq <;> simpa [eq] using high t) 1
  change g (1,1) ∈ Ioo (-π) π at upper
  have lo : g (1,0) ≤ 0 := le_of_not_gt fun h => (bot 1).not_ge
    (sin_nonneg_of_nonneg_of_le_pi h.le lower.2.le)
  have hi : 0 ≤ g (1,1) := le_of_not_gt fun h => (high 1).not_ge
    (sin_nonpos_of_nonpos_of_neg_pi_le h.le upper.1.le)
  obtain ⟨t,eq⟩ := intermediate_value_univ 0 1 (show Continuous (fun t => g (1,t)) by fun_prop)
    (show (0:ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
  change g (1,t) = 0 at eq
  have fail := rhs t
  rw [eq,cos_zero] at fail
  exact zero_le_one.not_gt fail

theorem square {F : ℝ × ℝ → ℂ} (cont : Continuous F)
    (left : ∀ t, 0 < (F (0,t)).re) (right : ∀ t, (F (1,t)).re < 0)
    (bottom : ∀ t, (F (t,0)).im < 0) (top : ∀ t, 0 < (F (t,1)).im) :
    ∃ p, F p = 0 := by
  by_contra! off
  have simple : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    let _ := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set (ℝ × ℝ))
    infer_instance
  obtain ⟨g,c,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_univ
    cont.continuousOn (by rintro ⟨z,_,e⟩;exact off z e)
  have read (x : ℝ × ℝ) : Complex.exp (g x) = F x := eq (mem_univ _)
  have gc := continuousOn_univ.mp c
  apply angle_obstruction (Complex.continuous_im.comp gc)
  · intro t
    have pos := left t
    rw [← read,Complex.exp_re] at pos
    exact pos_of_mul_pos_right pos (exp_pos _).le
  · intro t
    have neg := right t
    rw [← read,Complex.exp_re] at neg
    exact neg_of_mul_neg_right neg (exp_pos _).le
  · intro t
    have neg := bottom t
    rw [← read,Complex.exp_im] at neg
    exact neg_of_mul_neg_right neg (exp_pos _).le
  · intro t
    have pos := top t
    rw [← read,Complex.exp_im] at pos
    exact pos_of_mul_pos_right pos (exp_pos _).le

end Banks
end
end KiwiLean.R404.SquareDuality

#print axioms KiwiLean.R404.SquareDuality.Banks.square
