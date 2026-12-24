import KiwiLean.R007.DurfeeShapeLimit
/-! An integrable dominating profile for the scaled right and left
sides of the true Durfee distribution. The bound is uniform all the
way to infinity, not a local Taylor approximation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

theorem floor_quadratic (z:ℝ) (hz:0≤z) {j:ℕ} (hj:z≤(j:ℝ)+1):
    z^2/4-1≤((j*(j-1):ℕ):ℝ) := by
  have H:=pow_le_pow_left₀ hz hj 2
  cases j with
  | zero=>
    norm_num at H ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp H).2) (show 0≤1+z by linarith)]
  | succ j=>
    simp only [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_succ] at H ⊢
    nlinarith only [H,sq_nonneg (j:ℝ)]

theorem exp_floor_dom {M x:ℝ} (p:0<M) (h:1≤M) (hx:0≤x)
    {j:ℕ} (H:x*sqrt M≤(j:ℝ)+1):
    (expTilt M p:ℝ)^(j*(j-1))≤exp 1*exp (-(x^2)/4) := by
  rw [expTilt_pow,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ p).mpr
  have B:=floor_quadratic (x*sqrt M) (mul_nonneg hx (Real.sqrt_nonneg _)) H
  rw [mul_pow,Real.sq_sqrt p.le] at B
  linarith only [B,h]

def rightScaled (M:ℝ) (p:0<M) (x:ℝ):ℝ:=
  let q:=expTilt M p
  let m:=sideMode q
  sideWeight q (m+⌊x*sqrt M⌋₊)/sideWeight q m

def leftScaled (M:ℝ) (p:0<M) (x:ℝ):ℝ:=
  let q:=expTilt M p
  let m:=sideMode q
  let j:=⌊x*sqrt M⌋₊+1
  if j≤m then sideWeight q (m-j)/sideWeight q m else 0

theorem right_dom {M x:ℝ} (p:0<M) (h:1≤M) (hx:0≤x):
    0≤rightScaled M p x ∧ rightScaled M p x≤exp 1*exp (-(x^2)/4) := by
  let q:=expTilt M p;let j:=⌊x*sqrt M⌋₊
  refine ⟨div_nonneg (sideWeight_pos _ _).le (sideWeight_pos _ _).le,?_⟩
  apply le_trans _ (exp_floor_dom p h hx (Nat.lt_floor_add_one (x*sqrt M)).le)
  apply (div_le_iff₀ (sideWeight_pos _ _)).mpr
  simpa only [mul_comm (sideWeight q (sideMode q))] using upper_side_envelope q j

theorem left_dom {M x:ℝ} (p:0<M) (h:1≤M) (hx:0≤x):
    0≤leftScaled M p x ∧ leftScaled M p x≤exp 1*exp (-(x^2)/4) := by
  let q:=expTilt M p;let j:=⌊x*sqrt M⌋₊+1
  change 0≤(if j≤sideMode q then _ else 0) ∧ (if j≤sideMode q then _ else 0)≤_
  by_cases J:j≤sideMode q
  · rw [ite_eq_left J]
    refine ⟨div_nonneg (sideWeight_pos _ _).le (sideWeight_pos _ _).le,?_⟩
    have H:x*sqrt M≤(j:ℝ)+1:=by dsimp [j];push_cast;linarith only [Nat.lt_floor_add_one (x*sqrt M)]
    apply le_trans _ (exp_floor_dom p h hx H)
    apply (div_le_iff₀ (sideWeight_pos _ _)).mpr
    simpa only [mul_comm (sideWeight q (sideMode q))] using lower_side_envelope q j J
  · rw [ite_eq_right J];exact ⟨le_rfl,by positivity⟩

#print axioms right_dom
#print axioms left_dom
end KiwiLean.R007.SideCLT
