import KiwiLean.S0009.SpatialScale
import KiwiLean.S0009.Subdivide
import KiwiLean.S0009.NearSites

/-! A uniform maximal estimate on short spatial intervals by a
dyadic argument. The estimate for a high peak with a low left
endpoint will also be used inside a lower-bound construction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
def Crest (V : Tilt) (x : ℝ) (a : ℤ) (N : ℕ) : Set Word :=
  {w | ∃ z ∈ segment a N, x ≤ V.height w z}

def Miss (V : Tilt) (x y : ℝ) (a : ℤ) (N : ℕ) : Set Word :=
  V.Crest x a N ∩ {w | V.height w a < y}

lemma miss_zero (V : Tilt) (a : ℤ) {x y : ℝ} (p : y ≤ x) : V.Miss x y a 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro w ⟨⟨z,h,t⟩,s⟩
  have E : z = a := by simpa [segment] using h
  exact (not_lt_of_ge (p.trans (E ▸ t))) s

lemma finer_still {N : ℕ} {x : ℝ} {V : Tilt} {j : ℕ} (p : 0 ≤ x)
    (b : 512*16^j*(N*V.speed)*x ≤ 1) :
    512*16^(j+1)*((↑(N/16:ℕ))*V.speed)*x ≤ 1 := by
  have S := V.speed_pos
  have D : (↑(N/16:ℕ):ℝ)*16 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 16
  rw [pow_succ]
  apply le_trans _ b
  linarith [mul_le_mul_of_nonneg_right D (show 0 ≤ 512*16^j*V.speed*x by positivity)]

lemma chain_coeff {B : ℝ} (b : 0 ≤ B) (x d : ℝ) (j : ℕ) :
    (↑(16:ℕ):ℝ)*(B*exp (2-x-5*d-6*j) + 32*B*exp (2-x-5*d-6*↑(j+1))) ≤
      32*B*exp (2-x-5*d-6*j) := by
  rw [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,show 2-x-5*d-6*((j:ℝ)+1) =
    (2-x-5*d-6*j)+(-6) by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_left exp_six
    (show 0 ≤ B*exp (2-x-5*d-6*j) by positivity)]

namespace Reaches
variable {V : Tilt} {μ : Measure Word} [IsFiniteMeasure μ] {b : ℤ → ℝ}
    (R : V.Reaches μ b) (bn : ∀ z, 0 ≤ b z)
    {x d B : ℝ} (u : 1 ≤ x-d) (p : 1 ≤ d) (bp : 0 ≤ B)
include R bn u p bp

lemma link {a z : ℤ} {j : ℕ} (bz : b z ≤ B)
    (l : 512*16^j*((z-a).natAbs*V.speed)*x ≤ 1) :
    μ.real {w | threshold x d (j+1) ≤ V.height w z ∧ V.height w a < threshold x d j} ≤
      B*exp (2-x-5*d-6*j) := by
  have T := thresholds (zero_le_one.trans p) (x := x) (j+1)
  have f := dual_pos j
  rcases eq_or_ne z a with rfl|e
  · have g := threshold_gain p x j
    have H : threshold x d j ≤ threshold x d (j+1) := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg f (sub_neg.mpr h),Nat.cast_nonneg (α := ℝ) j]
    have E : {w | threshold x d (j+1) ≤ V.height w z ∧ V.height w z < threshold x d j} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => (not_lt_of_ge (H.trans hw.1)) hw.2
    rw [E,measureReal_empty]
    positivity
  apply le_trans _ ((R.deficit bn e.symm (u.trans T.1) (threshold x d j) f.le).trans _)
  · exact measureReal_mono (fun _ hw => ⟨hw.1,hw.2.le⟩)
  rw [show (a-z).natAbs = (z-a).natAbs by omega,mul_assoc (3:ℝ) (↑(z-a).natAbs:ℝ) V.speed]
  exact mul_le_mul bz (exp_le_exp.mpr (threshold_cost j u p
    (mul_nonneg (Nat.cast_nonneg _) V.speed_pos.le) l)) (exp_pos _).le bp

lemma miss {a : ℤ} {N j : ℕ} (bd : ∀ z ∈ segment a N, b z ≤ B)
    (l : 512*16^j*(N*V.speed)*x ≤ 1) :
    μ.real (V.Miss x (threshold x d j) a N) ≤ 32*B*exp (2-x-5*d-6*j) := by
  induction N using Nat.strong_induction_on generalizing a j with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|np
    · rw [miss_zero _ _ (thresholds (zero_le_one.trans p) _).2,measureReal_empty]
      positivity
    have xp : 0 ≤ x := by linarith
    let m := N/16
    let c := child a N m
    let E i := {w | threshold x d (j+1) ≤ V.height w (c i) ∧ V.height w a < threshold x d j}
    let F i := V.Miss x (threshold x d (j+1)) (c i) m
    apply le_trans _ (chain_coeff bp x d j)
    apply child_measure 16 (fun i => E i ∪ F i)
    · intro i _
      apply (measureReal_union_le _ _).trans
      apply add_le_add
      · have Q := child_start a N m i
        have D : (c i - a).natAbs ≤ N := by
          change a ≤ c i ∧ c i ≤ a+N at Q
          omega
        have S := V.speed_pos
        apply R.link bn u p bp (bd _ Q)
        apply le_trans _ l
        gcongr
      exact ih m (by unfold m;omega) (fun z hz =>
        bd z (child_inside a (Nat.div_le_self _ _) i hz)) (finer_still xp l)
    rintro w ⟨⟨z,hz,g⟩,t⟩
    obtain ⟨i,hi,e⟩ := child_cover (d := m) (t := 16) (by unfold m;omega) hz
    refine ⟨i,hi,?_⟩
    rcases le_or_gt (threshold x d (j+1)) (V.height w (c i)) with r|r
    · exact Or.inl ⟨r,t⟩
    exact Or.inr ⟨⟨z,e,g⟩,r⟩

end Reaches
end Tilt
end KiwiLean.S0009
