import KiwiLean.R033.PhysicalShiftedSpliceZones
import KiwiLean.R033.SpliceCentered

/-! A uniform budget verifies all three deterministic splice conditions.
The positive side uses a smaller auxiliary drift and the negative side
uses a centered polynomial. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def secondSpliceAnnulus (n H : ℕ) (c : ℝ) : Set (ℕ → ℝ) :=
  {u | ∀ rev : Bool, ∀ x : ℝ, exp (-1/(H:ℝ)) ≤ x → x ≤ 1 →
    (kac (n+1) (oldChart n u rev)).eval (-x) < 0 ∧
    0 < (kac (n+1) (fun j => c-oldChart n u rev j)).eval x}

def secondSpliceTolerance (κ c : ℝ) :=
  min (spliceTolerance κ) (spliceTolerance (min (κ/2) (c/6)))

theorem secondSpliceTolerance_pos {κ c : ℝ} (kp : 0 < κ) (cp : 0 < c) : 0 < secondSpliceTolerance κ c :=
  lt_min (spliceTolerance_pos kp) (spliceTolerance_pos (by positivity))

theorem second_splice_zones {n J L : ℕ} (even : Even n) (lp : 0 < L)
    (size : firstDyadSite J = 2*L) (jh : firstDyadSite J ≤ 2*(n/4))
    {κ δ D μ c : ℝ} (mp : 0 < μ) (kp : 0 < κ) (cp : 0 < c) (cb : 2*c ≤ min (κ/4) μ) (dn : 0 ≤ D)
    (collar : exp (1/((2*L:ℕ):ℝ)) ≤ 1+δ)
    (tail : ((2*L:ℕ):ℝ)*D*exp (-1/((2*L:ℕ):ℝ))^(n-2*L) ≤ κ/2)
    (room : μ*exp 1 ≤ κ/2*((L:ℝ)*exp (-1)))
    {u v m a b : ℕ → ℝ} (ha : a ∈ spliceWord L κ δ D) (hb : b ∈ spliceWord L κ δ D)
    (good : threePiece n (2*(n/4)) u v m ∈ secondSpliceAnnulus n (2*L) c)
    (small : ∀ s : ℝ, s^2=1 → spliceCost n J s u v m < secondSpliceTolerance κ c) :
    let w := threePiece n (2*(n/4)) u v m
    let z := threePiece n (2*L) a b (fun j => w j-μ)
    z n < 0 ∧ ∀ x : ℝ, (kac (n+1) z).eval x < 0 := by
  intro w z
  have word (r : Bool) : firstWord a b r ∈ spliceWord L κ δ D := by
    cases r
    · exact ha
    exact hb
  have close (r : Bool) (s : ℝ) (sg : s^2=1) :
      spliceCost n J s (firstWord u v r) (firstWord v u r) (oldChart n m r) <
        secondSpliceTolerance κ c := by
    rw [spliceCost_flip]; exact small s sg
  let k := min (κ/2) (c/6)
  have oldCap (r : Bool) (s : ℝ) (sg : s^2=1) :
      2*exp 1*runAbs (fun j => s^j*oldChart n w r j) (2*L) ≤ k*((L:ℝ)*exp (-1)) := by
    have eq : runAbs (fun j => s^j*oldChart n w r j) (2*L) =
        runAbs (fun j => s^j*firstWord u v r j) (2*L) := by
      apply runAbs_data
      intro j hj
      unfold w
      rw [spliceChart_eq u v m r j (by omega)]
      simp only [threePiece,ite_eq_left (show j < 2*(n/4) by omega)]
    rw [eq]
    apply splice_prefix_cost (N:=prefixCover (2*(n/4))) lp size sg
    apply lt_of_le_of_lt _ ((close r s sg).trans_le (min_le_right ..))
    unfold spliceCost
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (rowBill_nonneg _ _ (fun _ => runAbs_nonneg ..)))
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sqrt_nonneg _))
  have positive (r : Bool) : runAbs (oldChart n w r) (2*L) ≤ c/6*(L:ℝ) := by
    have top := oldCap r 1 (by norm_num)
    simp only [one_pow,one_mul] at top
    have ee : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
    have low : 1 ≤ 2*exp 1 := by linarith
    apply (le_mul_of_one_le_left (runAbs_nonneg ..) low).trans
    apply top.trans
    exact mul_le_mul (min_le_right ..)
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by norm_num)))
      (by positivity) (by positivity)
  refine shifted_splice_zones even lp (by omega) w a b mp kp cp cb dn collar tail
    (fun r => (word r).1) (fun r => (word r).2) ?_ (fun r x l h => (good r x l h).1)
    ?_ (fun r x l h => (good r x l h).2) ?_
  · intro r x hx
    obtain ⟨s,sg,se⟩ := real_signed_radius x
    have price := splice_interior_cost even lp size jh sg (firstWord u v r) (firstWord v u r)
      (oldChart n m r) (abs_nonneg x) hx kp ((close r s sg).trans_le (min_le_left ..))
    rw [se] at price
    have eq : interiorRead n (2*L) (oldChart n w r) x =
        interiorRead n (2*L) (threePiece n (2*(n/4)) (firstWord u v r) (firstWord v u r)
          (oldChart n m r)) x := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := (Finset.mem_Icc.mp hj).2
      exact congrArg (· * x^j) (spliceChart_eq u v m r j (by omega))
    rwa [eq]
  · intro r
    have a := (oldCap r (-1) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    linarith only [a,room]
  intro r
  push_cast
  linarith only [positive r,positive (!r),mul_nonneg cp.le (Nat.cast_nonneg (α:=ℝ) L)]

#print axioms second_splice_zones
end KiwiLean.R033
