import KiwiLean.S0005.CutRadial

/-! S0005. Actual displacements about the candidate point are obtained
by concatenating the two standardized tracks at their spatial scales. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

def L (p : Curve) (t u : ℝ) := p t - p (t-u)
def Rgt (p : Curve) (t u : ℝ) := p (t+u) - p t

namespace Plan
variable (P : Plan)
variable {n : ℕ} {p : ℝ → ℂ} {t : ℝ}

def jump (n : ℕ) (f q : Curve) :=
  ∀ s ∈ Icc (0:ℝ) 1, f (P.R (n+1)+(P.R n-P.R (n+1))*s) - f (P.R (n+1)) =
    (P.width n:ℂ)*q s

def sync (l r : Curve) :=
  ∀ n : ℕ, ∃ (i : Fin P.n) (u v : Curve), LeftShape u P.ε (P.r i) ∧
    RightShape v P.ε (P.r i) ∧ P.jump n l u ∧ P.jump n r v

theorem jump.back_left (n : ℕ) (p : Curve) (t : ℝ) :
    P.jump n (L p t) (back coord (t-P.R n) (t-P.R (n+1)) p) := by
  intro s hs
  have H := Complex.ofReal_ne_zero.mpr (P.width_pos n).ne'
  rw [back,history_eval hs,reverse,segment,segment]
  rw [show t-P.R (n+1)-(t-P.R n) = P.R n-P.R (n+1) by ring,
    mul_one,show t-P.R n+(P.R n-P.R (n+1))=t-P.R (n+1) by ring,
    show t-P.R n+(P.R n-P.R (n+1))*(1-s) =
      t - (P.R (n+1)+(P.R n-P.R (n+1))*s) by ring]
  unfold width at H ⊢
  rw [←mul_sub,mul_inv_cancel_left₀ H]
  simp [coord,L]

theorem jump.front_right (n : ℕ) (p : Curve) (t : ℝ) :
    P.jump n (Rgt p t) (front coord (t+P.R (n+1)) (t+P.R n) p) := by
  intro s hs
  have H := Complex.ofReal_ne_zero.mpr (P.width_pos n).ne'
  rw [front,history_eval hs,segment]
  rw [show t+P.R n-(t+P.R (n+1)) = P.R n-P.R (n+1) by ring,add_assoc]
  unfold width at H ⊢
  rw [mul_inv_cancel_left₀ H]
  simp [coord,Rgt]

theorem sync_of_trial (hp : Continuous p) (h : ∀ n : ℕ, p ∈ P.trial coord t n) :
    P.sync (L p t) (Rgt p t) := by
  intro n
  obtain ⟨i,hi,hj⟩ := mem_iUnion.mp ((h (n+1)).2 n (Nat.zero_le _) (Nat.lt_succ_self _))
  have C (a b : ℝ) : Continuous (back coord a b p) := by
    have H : Continuous (fun t => segment coord a b t p) := by
      unfold segment coord
      fun_prop
    exact continuous_const.sub (H.comp (show Continuous (fun r : ℝ =>
      1-max (0:ℝ) (min 1 r)) by fun_prop))
  have D (a b : ℝ) : Continuous (front coord a b p) := piece_cont hp a b
  have z (a b : ℝ) : back coord a b p 0 = 0 := by simp [back,history,reverse]
  have z' (a b : ℝ) : front coord a b p 0 = 0 := by simp [front,history,segment]
  exact ⟨i,_,_,left_shape (P.scales i) (C _ _) (z _ _) hi,
    right_shape (P.scales i) (D _ _) (z' _ _) hj,
    jump.back_left P n p t,jump.front_right P n p t⟩

theorem jump.value {f q : Curve} (h : P.jump n f q) {u : ℝ}
    (hu : u ∈ Icc (P.R (n+1)) (P.R n)) :
    ∃ s ∈ Icc (0:ℝ) 1, (f u).re - (f (P.R (n+1))).re = P.width n * (q s).re ∧
      (f u).im - (f (P.R (n+1))).im = P.width n * (q s).im := by
  have d := sub_pos.mpr (P.R_lt n)
  have e : (u-P.R (n+1))/(P.R n-P.R (n+1)) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.1) d.le,(div_le_one d).mpr (by linarith [hu.2])⟩
  have E := h _ e
  rw [mul_div_cancel₀ _ d.ne',add_sub_cancel] at E
  exact ⟨_,e,by simpa using congrArg Complex.re E,by simpa using congrArg Complex.im E⟩

theorem jump.end_bounds {f q : Curve} (h : P.jump n f q) (e : 2 ≤ (q 1).re)
    (b : |(q 1).im| ≤ 2) :
    2 * P.width n ≤ (f (P.R n)).re - (f (P.R (n+1))).re ∧
      |(f (P.R n)).im - (f (P.R (n+1))).im| ≤ 2 * P.width n := by
  have E := h 1 ⟨zero_le_one,le_rfl⟩
  rw [mul_one,add_sub_cancel] at E
  rw [←Complex.sub_re,←Complex.sub_im,E]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero,abs_mul,abs_of_pos (P.width_pos n)]
  constructor <;> nlinarith [P.width_pos n]

theorem sync.offsets (hp : Continuous p) (h : P.sync (L p t) (Rgt p t)) (n : ℕ) :
    (P.rad n ≤ (L p t (P.R n)).re ∧ |(L p t (P.R n)).im| ≤ 3 * P.rad n) ∧
    (P.rad n ≤ (Rgt p t (P.R n)).re ∧ |(Rgt p t (P.R n)).im| ≤ 3 * P.rad n) := by
  constructor
  · apply P.accumulated (by unfold L; fun_prop) (by simp [L]) _ n
    intro i
    obtain ⟨j,u,v,a,_,c,_⟩ := h i
    exact c.end_bounds P a.finish (a.height _ ⟨zero_le_one,le_rfl⟩)
  · apply P.accumulated (by unfold Rgt; fun_prop) (by simp [Rgt]) _ n
    intro i
    obtain ⟨j,u,v,_,b,_,d⟩ := h i
    exact d.end_bounds P b.finish (b.height _ ⟨zero_le_one,le_rfl⟩)

end Plan
#print axioms Plan.sync.offsets
end KiwiLean.S0005.Cut
