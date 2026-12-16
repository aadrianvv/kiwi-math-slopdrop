import KiwiLean.R398.KSFanTurn

/-!
# Comparing two nonintersecting branches by a square sweep

Parameterize a branch from z as z+t q(t), with a nonzero limiting
velocity at zero. The square of normalized differences compares one
branch at time r to the other at time tr. Only its last side contains
the unknown displacement between moving points. Swapping the two
branches negates that displacement without changing the increment.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan

open Set Metric Real Cardy Boundary
open scoped Topology
noncomputable section
open SC

def curve (z : ℂ) (q : ℝ → ℂ) (t : ℝ) := z + ↑t*q t

structure Leg (z : ℂ) (a : ℝ) (q : ℝ → ℂ) : Prop where
  cont : ContinuousOn q seg
  nz : ∀ t ∈ seg, q t ≠ 0
  size : ∀ t ∈ seg, ‖curve z q t‖ ≤ 1
  finish : curve z q 1 = direction a

def Apart (z : ℂ) (q p : ℝ → ℂ) :=
  ∀ r ∈ seg, ∀ t ∈ seg, 0 < r ∨ 0 < t → curve z q r ≠ curve z p t

def sweep (q p : ℝ → ℂ) (u : ℝ × ℝ) := q u.1 - ↑u.2*p (u.1*u.2)

variable {z : ℂ} {a b θ δ : ℝ} {q p : ℝ → ℂ}

theorem Apart.symm (off : Apart z q p) : Apart z p q :=
  fun _ hr _ ht pos => (off _ ht _ hr pos.symm).symm

theorem mul_mem {r t : ℝ} (hr : r ∈ seg) (ht : t ∈ seg) : r*t ∈ seg :=
  ⟨mul_nonneg hr.1 ht.1,(mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩

theorem Leg.sweep_cont (h : Leg z a q) (k : Leg z b p) :
    ContinuousOn (sweep q p) (seg ×ˢ seg) :=
  (h.cont.comp continuousOn_fst fun _ hu => hu.1).sub
    ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
      (k.cont.comp (continuousOn_fst.mul continuousOn_snd) fun _ hu => mul_mem hu.1 hu.2))

theorem sweep_start (eq : p 0 = direction θ*q 0) (t : ℝ) :
    sweep q p (0,t) = q 0*(1-↑t*direction θ) := by
  simp only [sweep,zero_mul,eq];ring

theorem start_slit (θp : 0 < θ) (θs : θ < 2*π) (t : ℝ) (ht : t ∈ seg) :
    1-↑t*direction θ ∈ Complex.slitPlane := by
  have far : ↑t*direction θ ≠ direction 0 := by
    intro eq
    have e := congrArg norm eq
    rw [norm_mul,unit,unit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_one] at e
    rw [e,Complex.ofReal_one,one_mul] at eq
    exact dir_ne θp (by linarith only [θs]) eq
  have h := root_slit (a := 0) (z := ↑t*direction θ) (by
    rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2) far
  simpa only [root,neg_zero,dir_zero,one_mul] using h

theorem sweep_end (h : Leg z a q) (p : ℝ → ℂ) (t : ℝ) :
    sweep q p (1,t) = direction a * root a (curve z p t) := by
  rw [root,mul_sub,mul_one,← mul_assoc,← dir_add,add_neg_cancel,dir_zero,one_mul,← h.finish]
  simp only [curve,sweep,Complex.ofReal_one,one_mul]
  ring

theorem Leg.sweep_ne (h : Leg z a q) (off : Apart z q p)
    (θp : 0 < θ) (θs : θ < 2*π) (eq : p 0 = direction θ*q 0) :
    ∀ u ∈ seg ×ˢ seg, sweep q p u ≠ 0 := by
  rintro ⟨r,t⟩ ⟨hr,ht⟩
  change r ∈ seg at hr
  change t ∈ seg at ht
  rcases hr.1.eq_or_lt with same|pos
  · subst r
    rw [sweep_start eq]
    exact mul_ne_zero (h.nz _ at_zero) (Complex.slitPlane_ne_zero (start_slit θp θs t ht))
  intro e
  have id : q r = ↑t*p (r*t) := sub_eq_zero.mp e
  apply off r hr (r*t) (mul_mem hr ht) (Or.inl pos)
  rw [curve,curve,id,Complex.ofReal_mul,mul_assoc]

def advance (z : ℂ) (a b : ℝ) :=
  (root a (direction b)).arg - (root a z).arg

theorem Leg.track (h : Leg z a q) (k : Leg z b p) (off : Apart z q p)
    (θp : 0 < θ) (θs : θ < 2*π) (eq : p 0 = direction θ*q 0) (turn : Turn q δ) :
    Turn (fun r => q r-p r) (δ + advance z a b - (θ/2-π/2)) := by
  have l : Turn (fun t => sweep q p (0,t)) (θ/2-π/2) := by
    have tr := (principal (by fun_prop) (start_slit θp θs)).scale (h.nz _ at_zero)
      (g := fun t => sweep q p (0,t)) (fun t _ => sweep_start eq t)
    simpa only [Complex.ofReal_one,one_mul,chord_arg θp θs,Complex.ofReal_zero,
      zero_mul,sub_zero,Complex.arg_one] using tr
  have r : Turn (fun t => sweep q p (1,t)) (advance z a b) := by
    have cont : ContinuousOn (fun t => root a (curve z p t)) seg := by
      unfold root curve
      exact continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul k.cont)))
    have n : direction a ≠ 0 := norm_ne_zero_iff.mp (by rw [unit];norm_num)
    have tr := (principal cont (fun t ht => root_slit (k.size t ht)
      (by rw [← h.finish];exact (off 1 at_one t ht (Or.inl zero_lt_one)).symm))).scale n
      (g := fun t => sweep q p (1,t)) (fun t _ => sweep_end h p t)
    have start : curve z p 0 = z := by simp [curve]
    simpa only [advance,k.finish,start] using tr
  have bottom : Turn (fun r => sweep q p (r,0)) δ :=
    turn.replace (by intro t _;simp [sweep])
  exact (square_turn (h.sweep_cont k) (h.sweep_ne off θp θs eq) bottom l r).replace
    (by intro t _;simp [sweep])

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan
