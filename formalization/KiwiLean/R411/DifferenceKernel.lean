import KiwiLean.R411.DualKernel

/-! # Localizing the dual functional by finite differences

An nth difference of a truncated (n−1)st power is nonnegative and
supported in the interval swept out by the steps. The steps need not
agree. This follows by the mean value theorem from the triangular case.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

def fd {A : Type*} [Sub A] : List ℝ → (ℝ → A) → ℝ → A
  | [], f, x => f x
  | h :: hs, f, x => fd hs f x - fd hs f (x+h)

def Positive (hs : List ℝ) := ∀ h ∈ hs, 0 < h

variable {hs : List ℝ} {n m : ℕ} {x y L : ℝ} {μ : StrongDual ℝ (Values L)}

theorem fd_deriv {f g : ℝ → ℝ} {c : ℝ} (hd : ∀ t, HasDerivAt f (c*g t) t)
    (hs : List ℝ) (x : ℝ) : HasDerivAt (fd hs f) (c*fd hs g x) x := by
  induction hs generalizing x with
  | nil => exact hd x
  | cons h hs ih =>
    have hh := (ih x).sub ((ih (x+h)).comp x ((hasDerivAt_id' x).add_const h))
    rw [mul_one,←mul_sub] at hh
    exact hh

theorem fd_hinge (hp : Positive hs) (hlen : hs.length = m+2) (x y : ℝ) :
    0 ≤ fd hs (fun t => hinge y t ^ (m+1)) x ∧
    (y ∉ Icc x (x+hs.sum) → fd hs (fun t => hinge y t ^ (m+1)) x = 0) := by
  induction m generalizing hs x with
  | zero =>
    match hs with
    | [] => simp at hlen
    | [a] => simp at hlen
    | a :: b :: hs =>
      have he : hs = [] := by simpa using hlen
      subst hs
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      simp only [fd,Nat.zero_add,pow_one,List.sum_cons,List.sum_nil,add_zero]
      constructor
      · have hh := hinge_order (x := x) (y := x+b) (a := y-a) (b := y)
          (by linarith) (by linarith)
        rw [show hinge (y-a) x = hinge y (x+a) by unfold hinge; congr 1; ring,
          show hinge (y-a) (x+b) = hinge y (x+a+b) by unfold hinge; congr 1; ring] at hh
        exact sub_nonneg.mpr hh
      · intro h
        rw [mem_Icc,not_and_or] at h
        unfold hinge
        rcases h with h|h
        · repeat' rw [max_eq_right (by linarith)]
          ring
        · repeat' rw [max_eq_left (by linarith)]
          ring
  | succ m ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have hh := hp h (by simp)
      have hp' : Positive hs := fun a ha => hp a (List.mem_cons_of_mem _ ha)
      have hl : hs.length = m+2 := by simp at hlen; omega
      let g := fun t => hinge y t ^ (m+1)
      let f := fun t => hinge y t ^ (m+1+1)
      have hd (t : ℝ) : HasDerivAt f (-((m:ℝ)+2)*g t) t := by
        convert hinge_deriv y t (show 0 < m+1 by omega) using 1
        unfold g
        push_cast
        ring
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fd hs f)
        (fun s => -((m:ℝ)+2)*fd hs g s) (show x < x+h by linarith)
        (fun s _ => (fd_deriv hd hs s).continuousAt.continuousWithinAt)
        (fun s _ => fd_deriv hd hs s)
      rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
      change 0 ≤ fd hs f x - fd hs f (x+h) ∧
        (y ∉ Icc x (x+(h::hs).sum) → fd hs f x - fd hs f (x+h) = 0)
      have hi := ih hp' hl t
      constructor
      · have hv : 0 ≤ ((m:ℝ)+2)*fd hs g t*h :=
          mul_nonneg (mul_nonneg (by positivity) hi.1) hh.le
        linarith only [hv,he]
      · intro hy
        have hg : fd hs g t = 0 := hi.2 (fun hc => hy
          ⟨ht.1.le.trans hc.1,hc.2.trans (by rw [List.sum_cons]; linarith [ht.2])⟩)
        rw [hg] at he
        linarith only [he]

theorem fd_truncated (hs : List ℝ) (L : ℝ) (m : ℕ) (x : ℝ) (y : Segment L) :
    fd hs (truncated L m) x y = fd hs (fun t => hinge y t ^ m) x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih => rw [fd,ContinuousMap.sub_apply,ih,ih,fd]

theorem fd_kernel (hs : List ℝ) (n : ℕ) (μ : StrongDual ℝ (Values L)) (x : ℝ) :
    fd hs (kernel n μ) x = μ (fd hs (truncated L (n-1)) x) := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih => rw [fd,ih,ih,fd,map_sub]

theorem fd_contact {F : ℝ → ℝ} {b u s : ℝ} (h : Support n L b (Objective n F) μ u)
    (hf : Frozen n L b F) (hn : 2 ≤ n) (hp : Positive hs) (hlen : hs.length = n)
    (hs' : |s| = 1) (hx : 0 < s*fd hs (kernel n μ) x) :
    ∃ t ∈ Icc 0 L ∩ Icc x (x+hs.sum), F t = s := by
  rw [fd_kernel] at hx
  refine h.contact hf hs' _ ?_ ?_ hx
  · intro y
    rw [fd_truncated,show n-1 = n-2+1 by omega]
    exact (fd_hinge hp (by omega : hs.length = n-2+2) x y).1
  · intro y hy
    rw [fd_truncated,show n-1 = n-2+1 by omega]
    exact (fd_hinge hp (by omega : hs.length = n-2+2) x y).2 hy

#print axioms fd_contact
end KiwiLean.R411.Collar
