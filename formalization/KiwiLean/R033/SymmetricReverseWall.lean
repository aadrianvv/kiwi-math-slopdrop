import KiwiLean.R033.LocalReverseWindows

/-! The two-end exponential wall, in the clock translating the terminal
point to s. On each fixed right half-line this is eventually exactly
the one-end wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def symmetricReverseWall (s L η : ℝ) (K : ℕ) (t : ℝ) :=
  L * exp (-η * min (t - reverseClock s K) (s - t))

def reverseEndWall (s L η t : ℝ) := L * exp (-η * (s-t))

theorem symmetricReverseWall_cont (s L η : ℝ) (K : ℕ) : Continuous (symmetricReverseWall s L η K) := by
  unfold symmetricReverseWall
  fun_prop

theorem reverseEndWall_cont (s L η : ℝ) : Continuous (reverseEndWall s L η) := by
  unfold reverseEndWall
  fun_prop

theorem symmetricReverseWall_nonneg {s L η : ℝ} (lp : 0 ≤ L) {K : ℕ} (t : ℝ) :
    0 ≤ symmetricReverseWall s L η K t :=
  mul_nonneg lp (exp_pos _).le

theorem reverseEndWall_nonneg {s L η : ℝ} (lp : 0 ≤ L) (t : ℝ) :
    0 ≤ reverseEndWall s L η t :=
  mul_nonneg lp (exp_pos _).le

theorem symmetricReverseWall_translate (s L η : ℝ) (K : ℕ) (x : ℝ) :
    symmetricReverseWall s L η K (x-(cutClock K-s)) =
      L * exp (-η * min (x-log 2) (cutClock K-x)) := by
  rw [symmetricReverseWall,reverseClock,cutClock_embedding]
  congr 4 <;> ring

theorem symmetricReverseWall_antitone (s : ℝ) {L η : ℝ} (lp : 0 ≤ L) (ep : 0 ≤ η) :
    Antitone (symmetricReverseWall s L η) := by
  intro i j ij t
  apply mul_le_mul_of_nonneg_left _ lp
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ep)
  apply min_le_min_right _ (sub_le_sub_left _ _)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij)
    (log_pos (by norm_num : (1:ℝ) < 2)).le) _

theorem symmetricReverseWall_eventually (s L η : ℝ) {K : ℕ → ℕ}
    (large : Tendsto K atTop atTop) (r : ℝ) :
    ∀ᶠ n in atTop, EqOn (symmetricReverseWall s L η (K n)) (reverseEndWall s L η) (Ici r) := by
  filter_upwards [((reverseClock_small s).comp large).eventually_le_atBot (2*r-s)] with n hn
  change reverseClock s (K n) ≤ _ at hn
  intro t ht
  change r ≤ t at ht
  rw [symmetricReverseWall,reverseEndWall,min_eq_right (by linarith only [hn,ht])]

theorem symmetricReverseWall_local {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s L η : ℝ} (lp : 0 ≤ L) (ep : 0 ≤ η)
    {K : ℕ → ℕ} (large : Tendsto K atTop atTop)
    (obs : ∀ (j : ℕ) (w : ℝ), 0 ≤ w → ∀ᶠ n in atTop, Nonempty (ReverseObservation F
      ((P n).map (reverseAt j)) (reverseClock s j) (symmetricReverseWall s L η (K n))
        (fun y t => y t) w)) :
    LocalReverseWindows F P s (reverseEndWall s L η) := by
  intro r
  obtain ⟨k,hk⟩ := (symmetricReverseWall_eventually s L η large r).exists
  refine ⟨symmetricReverseWall s L η (K k),hk,?_⟩
  intro j w wp
  filter_upwards [obs j w wp,large.eventually_ge_atTop (K k)] with n hn le
  obtain ⟨O⟩ := hn
  exact ⟨{ O with wall := fun t =>
    (O.wall t).trans (symmetricReverseWall_antitone s lp ep le t) }⟩

#print axioms symmetricReverseWall_local
end KiwiLean.R033
