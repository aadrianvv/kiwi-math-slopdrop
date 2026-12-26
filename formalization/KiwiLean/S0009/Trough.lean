import KiwiLean.S0009.SpatialChain

/-! A downcrossing estimate complementary to the upcrossing estimate
in SpatialChain. Heights on a short block are controlled simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def lid (x : ℝ) (j : ℕ) := x+1/2^j

lemma lid_bounds (x : ℝ) (j : ℕ) : x ≤ lid x j ∧ lid x j ≤ x+2 := by
  have H := div_le_self (by norm_num : (0:ℝ) ≤ 1) (one_le_pow₀ (n := j)
    (by norm_num : (1:ℝ) ≤ 2))
  unfold lid
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma lid_gap (x : ℝ) (j : ℕ) :
    6+6*j ≤ dual j*(lid x j-lid x (j+1)) := by
  rw [show lid x j-lid x (j+1) =
    threshold x 1 (j+1)-threshold x 1 j by unfold lid threshold;ring]
  simpa only [mul_one] using (threshold_gain (d := 1) le_rfl x j)

lemma lid_cost {δ x : ℝ} (j : ℕ) (u : 1 ≤ x) (q : 0 ≤ δ)
    (b : 512*16^j*δ*(x+2) ≤ 1) :
    1-lid x j-dual j*(lid x j-lid x (j+1)) +
      3*δ*dual j*(1+dual j)*lid x j ≤ 2-x-5*1-6*j := by
  obtain ⟨a,c⟩ := lid_bounds x j
  have xp : 0 ≤ x := by linarith
  have H := dual_pos j
  have T : 3*δ*dual j*(1+dual j)*lid x j ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left c (by positivity)).trans
    apply le_trans _ b
    linarith [mul_le_mul_of_nonneg_right (dual_quad j) (show 0 ≤ δ*(x+2) by positivity)]
  linarith [lid_gap x j]

def Trough (V : Tilt) (x : ℝ) (j : ℕ) (a : ℤ) (N : ℕ) : Set Word :=
  {w | lid x j ≤ V.height w a ∧ ∃ z ∈ segment a N, V.height w z < x}

def Hole (V : Tilt) (x : ℝ) (a : ℤ) (N : ℕ) : Set Word :=
  V.Crest (x+2) a N ∩ {w | ∃ z ∈ segment a N, V.height w z < x}

namespace Reaches
variable {V : Tilt} {μ : Measure Word} [IsFiniteMeasure μ]
    (R : V.Reaches μ V.corr) {x : ℝ} (u : 1 ≤ x)
include R u

lemma lid_link {a z : ℤ} {j : ℕ}
    (l : 512*16^j*((z-a).natAbs*V.speed)*(x+2) ≤ 1) :
    μ.real {w | lid x j ≤ V.height w a ∧ V.height w z < lid x (j+1)} ≤
      1*exp (2-x-5*1-6*j) := by
  have f := dual_pos j
  rcases eq_or_ne z a with rfl|e
  · have H : lid x (j+1) ≤ lid x j := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg f (sub_neg.mpr h),Nat.cast_nonneg (α := ℝ) j,lid_gap x j]
    have E : {w | lid x j ≤ V.height w z ∧ V.height w z < lid x (j+1)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => (not_lt_of_ge (H.trans hw.1)) hw.2
    rw [E,measureReal_empty]
    positivity
  apply le_trans _ ((R.deficit (fun i => (V.corr_pos i).le) e
    (u.trans (lid_bounds x j).1) (lid x (j+1)) f.le).trans _)
  · exact measureReal_mono (fun _ hw => ⟨hw.1,hw.2.le⟩)
  rw [mul_assoc (3:ℝ) (↑(z-a).natAbs:ℝ) V.speed]
  exact mul_le_mul (pow_le_one₀ V.rp.le V.ru.le) (exp_le_exp.mpr (lid_cost j u
    (mul_nonneg (Nat.cast_nonneg _) V.speed_pos.le) l)) (exp_pos _).le zero_le_one

lemma trough {a : ℤ} {N j : ℕ} (l : 512*16^j*(N*V.speed)*(x+2) ≤ 1) :
    μ.real (V.Trough x j a N) ≤ 32*1*exp (2-x-5*1-6*j) := by
  induction N using Nat.strong_induction_on generalizing a j with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|np
    · have E : V.Trough x j a 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro w ⟨k,z,hz,t⟩
        obtain rfl : z = a := by simpa [segment] using hz
        exact (not_lt_of_ge ((lid_bounds x j).1.trans k)) t
      rw [E,measureReal_empty]
      positivity
    have xp : 0 ≤ x+2 := by linarith
    let m := N/16
    let c := child a N m
    let E i := {w | lid x j ≤ V.height w a ∧ V.height w (c i) < lid x (j+1)}
    let F i := V.Trough x (j+1) (c i) m
    apply le_trans _ (chain_coeff zero_le_one x 1 j)
    apply child_measure 16 (fun i => E i ∪ F i)
    · intro i _
      apply (measureReal_union_le _ _).trans
      apply add_le_add
      · have Q := child_start a N m i
        have D : (c i - a).natAbs ≤ N := by
          change a ≤ c i ∧ c i ≤ a+N at Q
          omega
        have S := V.speed_pos
        apply R.lid_link u
        apply le_trans _ l
        gcongr
      exact ih m (by unfold m;omega) (finer_still xp l)
    rintro w ⟨k,z,hz,t⟩
    obtain ⟨i,hi,e⟩ := child_cover (d := m) (t := 16) (by unfold m;omega) hz
    refine ⟨i,hi,?_⟩
    rcases lt_or_ge (V.height w (c i)) (lid x (j+1)) with r|r
    · exact Or.inl ⟨k,r⟩
    exact Or.inr ⟨r,z,e,t⟩

lemma hole {a : ℤ} {N j : ℕ} (l : 512*16^j*(N*V.speed)*(x+2) ≤ 1) :
    μ.real (V.Hole x a N) ≤ 64*exp (-6*j) := by
  have D : lid x j ≤ threshold (x+2) 1 j := by
    unfold lid threshold
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1)
      (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2))]
  have E : V.Hole x a N ⊆ V.Miss (x+2) (threshold (x+2) 1 j) a N ∪ V.Trough x j a N := by
    rintro w ⟨g,f⟩
    rcases lt_or_ge (V.height w a) (threshold (x+2) 1 j) with p|p
    · exact Or.inl ⟨g,p⟩
    exact Or.inr ⟨D.trans p,f⟩
  apply ((measureReal_mono E).trans (measureReal_union_le _ _)).trans
  apply (add_le_add (R.miss (fun i => (V.corr_pos i).le) (by linarith) le_rfl
    zero_le_one (fun _ _ => pow_le_one₀ V.rp.le V.ru.le) l) (R.trough u l)).trans
  linarith [exp_le_exp.mpr (show 2-x-5*1-6*j ≤ -6*j by linarith),
    exp_le_exp.mpr (show 2-(x+2)-5*1-6*j ≤ -6*j by linarith)]

end Reaches
end Tilt
end KiwiLean.S0009
