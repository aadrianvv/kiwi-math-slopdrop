import KiwiLean.R552.LocalTestOperator

/-! # The finite local test at every positive activity

Solve the tridiagonal system with a positive killing term, then apply
the same positivity argument to its discrete derivative. The index
outside the finite range is clamped, so all endpoint terms with zero
coefficient are handled by the same formulas.
-/

set_option autoImplicit false

open Set Finset
noncomputable section
namespace KiwiLean.R552

private def clamp (D i : ℕ) : Fin (D+1) := ⟨min i D,Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem clamp_coe {D : ℕ} (i : Fin (D+1)) : clamp D i.1 = i :=
  Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2))

def occupancyTestOp (D : ℕ) (x : ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 + 2*x*i) * h i + ((D:ℝ)-i) * (h i - h (i+1)) +
    x*i*((i:ℝ)-1) * (h i - h (i-1))

def occupancySlopeOp (D : ℕ) (x : ℝ) (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 + 4*x*i) * g i + ((D:ℝ)-i-1) * (g i - g (i+1)) +
    x*i*((i:ℝ)-1) * (g i - g (i-1))

private theorem back_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ x*i*((i:ℝ)-1) := by
  by_cases h : i = 0
  · simp [h]
  · have hi : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    positivity

private theorem forward_nonneg {D : ℕ} (i : Fin (D+1)) : 0 ≤ (D:ℝ) - (i:ℕ) :=
  sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt_succ i.2))

private theorem exists_local_test (D : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ h : ℕ → ℝ, (∀ i, h i = h (min i D)) ∧ (∀ i ≤ D, 0 < h i) ∧
      ∀ i ≤ D, occupancyTestOp D x h i = 1 := by
  let p (i : Fin (D+1)) := clamp D (i.1-1)
  let n (i : Fin (D+1)) := clamp D (i.1+1)
  let c (i : Fin (D+1)) := (1:ℝ)+2*x*(i:ℕ)
  let a (i : Fin (D+1)) := (D:ℝ)-(i:ℕ)
  let b (i : Fin (D+1)) := x*(i:ℕ)*(((i:ℕ):ℝ)-1)
  have hc (i : Fin (D+1)) : 0 < c i := by dsimp [c]; positivity
  obtain ⟨f,hf⟩ := triOp_surjective (p := p) (n := n) hc forward_nonneg
    (fun i => back_nonneg hx i.1) (fun _ => 1)
  have hpos := triOp_pos (p := p) (n := n) hc forward_nonneg
    (fun i => back_nonneg hx i.1) (f := f) (fun i => by rw [hf]; exact zero_lt_one)
  let h (i : ℕ) := f (clamp D i)
  refine ⟨h,fun i => ?_,fun i _ => hpos (clamp D i),fun i hi => ?_⟩
  · change f (clamp D i) = f (clamp D (min i D))
    rw [show clamp D (min i D) = clamp D i by apply Fin.ext; simp [clamp]]
  · let j : Fin (D+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have H := congrFun hf j
    change c j * f j + a j * (f j - f (n j)) + b j * (f j - f (p j)) = 1 at H
    simpa [occupancyTestOp,h,p,n,c,a,b,show clamp D i = j from clamp_coe j,j] using H

private theorem slopeOp_sub (D : ℕ) (x : ℝ) (h : ℕ → ℝ) (i : ℕ) :
    occupancyTestOp D x h i - occupancyTestOp D x h (i+1) =
      occupancySlopeOp D x (fun i => h i - h (i+1)) i - 2*x*h (i+1) := by
  cases i with
  | zero =>
    simp [occupancyTestOp,occupancySlopeOp]
    ring
  | succ i =>
    simp only [occupancyTestOp,occupancySlopeOp,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel]
    ring

private theorem slopes_positive (D : ℕ) {x : ℝ} (hx : 0 < x)
    {h : ℕ → ℝ} (hp : ∀ i ≤ D+1, 0 < h i) (hs : ∀ i ≤ D+1, occupancyTestOp (D+1) x h i = 1) :
    ∀ i ≤ D, 0 < h i - h (i+1) := by
  let g (i : Fin (D+1)) := h i.1 - h (i.1+1)
  let p (i : Fin (D+1)) := clamp D (i.1-1)
  let n (i : Fin (D+1)) := clamp D (i.1+1)
  let c (i : Fin (D+1)) := (2:ℝ)+4*x*(i:ℕ)
  let a (i : Fin (D+1)) := (D:ℝ)-(i:ℕ)
  let b (i : Fin (D+1)) := x*(i:ℕ)*(((i:ℕ):ℝ)-1)
  have hc (i : Fin (D+1)) : 0 < c i := by dsimp [c]; positivity
  have he (i : Fin (D+1)) :
      triOp p n c a b g i = occupancySlopeOp (D+1) x (fun i => h i - h (i+1)) i.1 := by
    change c i * g i + a i * (g i - g (n i)) + b i * (g i - g (p i)) = _
    have hi : i.1 ≤ D := Nat.le_of_lt_succ i.2
    have hprev : min (i.1-1) D = i.1-1 := min_eq_left (by omega)
    dsimp [occupancySlopeOp,g,p,n,c,a,b,clamp]
    rw [hprev]
    push_cast
    by_cases hD : i.1 = D
    · simp [hD]
    · rw [min_eq_left (by omega : i.1+1 ≤ D)]
      ring
  have hg (i : Fin (D+1)) : 0 < triOp p n c a b g i := by
    rw [he]
    have hk : i.1 + 1 ≤ D+1 := Nat.succ_le_iff.mpr i.2
    have e := slopeOp_sub (D+1) x h i.1
    rw [hs _ (by omega),hs _ hk,sub_self] at e
    have hp' := hp _ hk
    linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hx) hp']
  intro i hi
  exact triOp_pos hc forward_nonneg (fun i => back_nonneg hx.le i.1) hg ⟨i,Nat.lt_succ_of_le hi⟩

private def boundary (d : ℕ) (x : ℝ) (h : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((d:ℝ)-r)*h r - x*r*((r:ℝ)-1)*h (r-1)

private theorem boundary_step (D : ℕ) (x : ℝ) (h : ℕ → ℝ) (r : ℕ) :
    boundary (D+1) x h r - boundary (D+1) x h (r+1) = occupancyTestOp D x h r := by
  simp only [boundary,occupancyTestOp,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

private theorem boundary_test {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i ≤ D, occupancyTestOp D x h i = 1) (r : ℕ) (hr : r ≤ D+1) :
    boundary (D+1) x h r = ((D+1:ℕ):ℝ) * h 0 - (r:ℝ) := by
  induction r with
  | zero => simp [boundary]
  | succ r ih =>
    have he := boundary_step D x h r
    rw [hs _ (by omega),ih (by omega)] at he
    push_cast at he ⊢
    linarith

/-- Solved, positive, nonincreasing local test with the exact telescope
and with the strict slopes below the last index. -/
theorem exists_occupancyTest (D : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ h : ℕ → ℝ, Antitone h ∧ (∀ i ≤ D, 0 < h i) ∧ (∀ i < D, h (i+1) < h i) ∧
      ∀ r ≤ D+1,
        (((D+1:ℕ):ℝ)-r)*h r - x*r*(↑(r-1):ℝ)*h (r-1) =
          ((D+1:ℕ):ℝ)*h 0-r := by
  obtain ⟨h,hcl,hp,he⟩ := exists_local_test D x hx.le
  have hstrict : ∀ i < D, h (i+1) < h i := by
    cases D with
    | zero => intro i hi; omega
    | succ D =>
      intro i hi
      exact sub_pos.mp (slopes_positive D hx hp he i (Nat.le_of_lt_succ hi))
  refine ⟨h,antitone_nat_of_succ_le ?_,hp,hstrict,?_⟩
  · intro i
    by_cases hi : i < D
    · exact (hstrict i hi).le
    · rw [hcl (i+1),hcl i,min_eq_right (by omega),min_eq_right (by omega)]
  · intro r hr
    have ht := boundary_test he r hr
    unfold boundary at ht
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.cast_sub (Nat.succ_pos _),Nat.cast_one]
      exact ht

end KiwiLean.R552
