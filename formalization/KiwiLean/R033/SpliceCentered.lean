import KiwiLean.R033.SpliceInteriorPrice

/-! Two ordinary choices of replacement prefixes make a strictly
negative polynomial whenever the remote charts pass and the old
coefficient rows have small budget. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def spliceAnnulus (n H : ℕ) : Set (ℕ → ℝ) :=
  {u | ∀ r : Bool, ∀ x : ℝ, exp (-1/(H:ℝ)) ≤ |x| → |x| ≤ 1 →
    (kac (n+1) (oldChart n u r)).eval x < 0}

def spliceWord (L : ℕ) (κ δ D : ℝ) : Set (ℕ → ℝ) :=
  {v | (∀ x : ℝ, |x| ≤ 1+δ → (kac (2*L) v).eval x ≤ -(κ*evenMass L x)) ∧
    ∀ j < 2*L, |v j| ≤ D}

def spliceCost (n J : ℕ) (s : ℝ) (u v m : ℕ → ℝ) : ℝ :=
  let h := 2*(n/4)
  let N := prefixCover h
  resampleRowBill J N (cutRun s u) + resampleRowBill J N (cutRun s v) +
    middleMark n (((h:ℝ)+1)^2) m

theorem spliceCost_flip (n J : ℕ) (s : ℝ) (u v m : ℕ → ℝ) (r : Bool) :
    spliceCost n J s (firstWord u v r) (firstWord v u r) (oldChart n m r) =
      spliceCost n J s u v m := by
  cases r
  · rfl
  simp only [firstWord,ite_true,spliceCost,add_comm
    (resampleRowBill _ _ (cutRun s v))]
  exact congrArg (_ + ·) (middleMark_reflection n _ m)

theorem spliceChart_eq {n : ℕ} (u v m : ℕ → ℝ) (r : Bool) (j : ℕ) (hj : j ≤ n) :
    oldChart n (threePiece n (2*(n/4)) u v m) r j =
      threePiece n (2*(n/4)) (firstWord u v r) (firstWord v u r) (oldChart n m r) j := by
  cases r
  · rfl
  exact threePiece_flip (by omega) hj u v m

theorem splice_centered {n J L : ℕ} (even : Even n) (lp : 0 < L)
    (size : firstDyadSite J = 2*L) (jh : firstDyadSite J ≤ 2*(n/4))
    {κ δ D : ℝ} (kp : 0 < κ) (dn : 0 ≤ D)
    (collar : exp (1/((2*L:ℕ):ℝ)) ≤ 1+δ)
    (tail : ((2*L:ℕ):ℝ)*D*exp (-1/((2*L:ℕ):ℝ))^(n-2*L) ≤ κ/2)
    {u v m a b : ℕ → ℝ} (ha : a ∈ spliceWord L κ δ D) (hb : b ∈ spliceWord L κ δ D)
    (good : threePiece n (2*(n/4)) u v m ∈ spliceAnnulus n (2*L))
    (small : ∀ s : ℝ, s^2=1 → spliceCost n J s u v m < spliceTolerance κ) :
    let w := threePiece n (2*(n/4)) u v m
    let z := threePiece n (2*L) a b w
    z n < 0 ∧ ∀ x : ℝ, (kac (n+1) z).eval x < 0 := by
  intro w z
  let e := exp (-1/((2*L:ℕ):ℝ))
  have ep : 0 < e := exp_pos _
  have bound : e ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have cut : 2*(2*L) ≤ n := by omega
  have word (r : Bool) : firstWord a b r ∈ spliceWord L κ δ D := by
    cases r
    · exact ha
    exact hb
  have flip (r : Bool) : firstWord b a r = firstWord a b (!r) := by cases r <;>rfl
  have close (r : Bool) (s : ℝ) (sg : s^2=1) :
      spliceCost n J s (firstWord u v r) (firstWord v u r) (oldChart n m r) <
        spliceTolerance κ := by
    rw [spliceCost_flip]; exact small s sg
  have oldCap (r : Bool) (s : ℝ) (sg : s^2=1) :
      2*exp 1*runAbs (fun j => s^j*oldChart n w r j) (2*L) ≤ κ*((L:ℝ)*exp (-1)) := by
    have eq : runAbs (fun j => s^j*oldChart n w r j) (2*L) =
        runAbs (fun j => s^j*firstWord u v r j) (2*L) := by
      apply runAbs_data
      intro j hj
      unfold w
      rw [spliceChart_eq u v m r j (by omega)]
      simp only [threePiece,ite_eq_left (show j < 2*(n/4) by omega)]
    rw [eq]
    apply splice_prefix_cost (N:=prefixCover (2*(n/4))) lp size sg
    apply lt_of_le_of_lt _ (close r s sg)
    unfold spliceCost
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (rowBill_nonneg _ _ (fun _ => runAbs_nonneg ..)))
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sqrt_nonneg _))
  apply splice_physical_zones even cut w a b ep (fun _ x => κ*evenMass L x)
  · intro r x hx
    have xu := hx.trans bound
    have one : 1 ≤ exp (1/((2*L:ℕ):ℝ)) := one_le_exp_iff.mpr (by positivity)
    have mass : 1 ≤ evenMass L x := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lp.ne'
      exact evenMass_first k x
    refine ⟨(word r).1 x ((xu.trans one).trans collar),?_,?_⟩
    · obtain ⟨s,sg,se⟩ := real_signed_radius x
      have c := splice_interior_cost even lp size jh sg (firstWord u v r) (firstWord v u r)
        (oldChart n m r) (abs_nonneg x) hx kp (close r s sg)
      rw [se] at c
      have eq : interiorRead n (2*L) (oldChart n w r) x =
          interiorRead n (2*L) (threePiece n (2*(n/4)) (firstWord u v r) (firstWord v u r)
            (oldChart n m r)) x := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := (Finset.mem_Icc.mp hj).2
        exact congrArg (· * x^j) (spliceChart_eq u v m r j (by omega))
      rwa [eq]
    rw [flip]
    exact (reflected_end_bound cut _ hx bound dn (word (!r)).2).trans
      (tail.trans (by linarith only [mul_le_mul_of_nonneg_left mass kp.le]))
  intro r x lo hi
  obtain ⟨l,h,bnd⟩ := reciprocal_clock_bounds (by omega : 0<2*L) lo hi
  refine ⟨good r x lo hi,fresh_clock_advance lp _ _ kp.le lo bnd collar (word r).1 (oldCap r),?_⟩
  rw [flip,chart_word_reversed (by omega)]
  exact fresh_clock_advance lp _ _ kp.le l h collar (word (!r)).1 (oldCap (!r))

#print axioms splice_centered
end KiwiLean.R033
