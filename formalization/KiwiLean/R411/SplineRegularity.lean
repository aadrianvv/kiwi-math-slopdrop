import KiwiLean.R411.SplineEnvelope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Regularity of the actual half-line test functions in Karlin §7.
The alternating signs preserve the sharp Lipschitz constant through both knots. -/
noncomputable section
namespace KiwiLean.R411.Spline
open Set Filter
open scoped Topology

def hinge (a x : ℝ) : ℝ := max (a - x) 0

theorem hinge_deriv (a x : ℝ) {m : ℕ} (hm : 0 < m) :
    HasDerivAt (fun y => hinge a y ^ (m+1)) ((m+1 : ℝ) * hinge a x ^ m * (-1)) x := by
  have left : HasDerivAt (fun y => (a-y)^(m+1)) ((m+1 : ℝ) * (a-x)^m * (-1)) x := by
    simpa using ((hasDerivAt_id' x).const_sub a).fun_pow (m+1)
  have he (y : ℝ) (hy : y ≤ a) : hinge a y = a-y := max_eq_left (sub_nonneg.mpr hy)
  have hz (y : ℝ) (hy : a ≤ y) : hinge a y = 0 := max_eq_right (sub_nonpos.mpr hy)
  rcases lt_trichotomy x a with h|rfl|h
  · rw [he x h.le]
    exact left.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun y hy => by
      simp only [he y (le_of_lt hy)])
  · rw [hz x le_rfl, zero_pow hm.ne', mul_zero, zero_mul]
    rw [sub_self, zero_pow hm.ne', mul_zero, zero_mul] at left
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    apply HasDerivWithinAt.union
    · exact left.hasDerivWithinAt.congr (fun y hy => by rw [he y hy]) (by rw [he x le_rfl])
    · exact (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by rw [hz y hy, zero_pow (Nat.succ_ne_zero m)])
        (by rw [hz x le_rfl, zero_pow (Nat.succ_ne_zero m)])
  · rw [hz x h.le, zero_pow hm.ne', mul_zero, zero_mul]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ((lt_mem_nhds h).mono
      fun y hy => by simp only [hz y (le_of_lt hy), zero_pow (Nat.succ_ne_zero m)])

def profile (a b c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * hinge a x ^ n - 2 * hinge b x ^ n + hinge c x ^ n

theorem profile_deriv (a b c x : ℝ) {m : ℕ} (hm : 0 < m) :
    HasDerivAt (profile a b c (m+1)) (-(m+1 : ℝ) * profile a b c m x) x := by
  have H := (((hinge_deriv a x hm).const_mul 2).sub
    ((hinge_deriv b x hm).const_mul 2)).add (hinge_deriv c x hm)
  convert H using 1
  · rfl
  unfold profile
  ring

private theorem hinge_order {x y a b : ℝ} (h : x ≤ y) (hab : a ≤ b) :
    hinge a x - hinge a y ≤ hinge b x - hinge b y := by
  unfold hinge
  rcases le_total a x with ha|ha
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr (ha.trans h))]
    rw [sub_self, sub_nonneg]
    exact max_le_max (sub_le_sub_left h b) le_rfl
  rcases le_total y a with hy|hy
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (sub_nonneg.mpr (ha.trans hab)), max_eq_left (sub_nonneg.mpr (hy.trans hab))]
    linarith
  rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hy),
    max_eq_left (sub_nonneg.mpr (ha.trans hab))]
  exact le_sub_comm.mp (max_le (by linarith) (by linarith))


private theorem profile_left {a b c x y : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h : x ≤ y) :
    |profile a b c 1 x - profile a b c 1 y| ≤ y-x := by
  have ha : hinge a y ≤ hinge a x := max_le_max (sub_le_sub_left h a) le_rfl
  have hc : hinge c x - hinge c y ≤ y-x := by
    unfold hinge
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (c-y) (0:ℝ)])
      (by linarith [le_max_right (c-y) (0:ℝ)])
  simp only [profile, pow_one, abs_le]
  constructor <;> linarith only [ha, hc, hinge_order h hab, hinge_order h hbc]

theorem profile_lip {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (x y : ℝ) :
    |profile a b c 1 x - profile a b c 1 y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact profile_left hab hbc h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact profile_left hab hbc h

def sigma (n : ℕ) : ℝ := 2^(n-1) * n.factorial

def candidate (a b c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2^(n-1) * profile a b c n x - 283/320

def jetAt (a b c : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ)^k * sigma n / (n-k).factorial) * profile a b c (n-k) x -
    (if k = 0 then 283/320 else 0)

theorem jet_step (a b c x : ℝ) (n k : ℕ) (hk : k+1 < n) :
    HasDerivAt (jetAt a b c n k) (jetAt a b c n (k+1) x) x := by
  let m := n-(k+1)
  have he : n-k=m+1 := by unfold m; omega
  have hm : 0 < m := Nat.sub_pos_of_lt hk
  unfold jetAt
  rw [he]
  have h := ((profile_deriv a b c x hm).const_mul
    ((-1:ℝ)^k * sigma n / (↑(m+1).factorial : ℝ))).sub_const
    (if k = 0 then (283:ℝ)/320 else 0)
  convert h using 1
  simp only [Nat.succ_ne_zero, ite_false, sub_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  change (-1:ℝ)^k * -1 * sigma n / m.factorial * profile a b c m x = _
  have hn : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem candidate_jet (a b c : ℝ) (n k : ℕ) (hk : k < n) :
    iteratedDeriv k (candidate a b c n) = jetAt a b c n k := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    funext x
    simp only [jetAt, pow_zero, one_mul, sigma, Nat.sub_zero, ite_true, candidate]
    rw [mul_div_cancel_right₀ _ (by positivity)]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    exact funext fun x => (jet_step a b c x n k hk).deriv

theorem candidate_smooth (a b c : ℝ) (n : ℕ) (hn : 0 < n) :
    ContDiff ℝ (↑(n-1 : ℕ)) (candidate a b c n) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro j hj
    rw [candidate_jet _ _ _ _ _ (by omega)]
    unfold jetAt profile hinge
    fun_prop
  · intro j hj
    rw [candidate_jet _ _ _ _ _ (by omega)]
    exact fun x => (jet_step a b c x n j (by omega)).differentiableAt

theorem candidate_sharp {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) (hn : 0 < n)
    (x y : ℝ) :
    |iteratedDeriv (n-1) (candidate a b c n) x - iteratedDeriv (n-1) (candidate a b c n) y|
      ≤ sigma n * |x-y| := by
  rw [candidate_jet _ _ _ _ _ (by omega)]
  unfold jetAt
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, show n-(n-1)=1 by omega,
    Nat.factorial_one, Nat.cast_one, div_one, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (show 0 ≤ sigma n by unfold sigma; positivity)]
  exact mul_le_mul_of_nonneg_left (profile_lip hab hbc x y) (by unfold sigma; positivity)

#print axioms candidate_smooth
#print axioms candidate_sharp
end KiwiLean.R411.Spline
