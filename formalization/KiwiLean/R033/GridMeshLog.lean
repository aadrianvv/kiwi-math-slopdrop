import KiwiLean.R033.GridLogBounds

/-! At a reciprocal-square spacing, the observation grid loses only a polynomial factor in survival price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def GridContinuumEstimate (G : PathLaw stationary) (C : ℝ) :=
  ∀ (n : ℕ) {h D : ℝ}, 0 < h → h ≤ 1 → 0 ≤ D →
    sechGridPrice G (n+1) h ≤ exp (C*(n*h+1)*h*D) * survival G.samples G.μ (n*h) +
      (n:ℝ)*C*exp (-D)

theorem grid_mesh_price (G : PathLaw stationary) {C : ℝ} (cp : 0 < C)
    (bound : GridContinuumEstimate G C) {n : ℕ} {h t : ℝ} (hp : 0 < h) (hh : h ≤ 1/2)
    (tp : 1 ≤ t) (len : n*h = t) (size : 2*t^2*h = 1)
    (lo : exp (-t) ≤ survival G.samples G.μ t) :
    sechGridPrice G (n+2) h ≤ (exp (3*C)+C)*((n:ℝ)+2)*survival G.samples G.μ t := by
  let S := survival G.samples G.μ
  have sp : 0 ≤ S t := measureReal_nonneg
  have tn : 0 ≤ t := by linarith
  have gain : C*((t+h)+1)*h*t ≤ 3*C := by
    calc
      _ ≤ C*(3*t)*h*t := by gcongr; linarith
      _ = 3*C/2 := by linear_combination 3*C/2 * size
      _ ≤ _ := by linarith
  have H := bound (n+1) hp (by linarith) tn
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,len] at H
  refine H.trans ?_
  have e := mul_le_mul (exp_le_exp.mpr gain)
    (sech_antitone G (le_add_of_nonneg_right hp.le : t ≤ t+h)) measureReal_nonneg (exp_pos _).le
  refine (add_le_add e (mul_le_mul_of_nonneg_left lo (by positivity :
    0 ≤ ((n:ℝ)+1)*C))).trans ?_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ sp
  nlinarith [exp_pos (3*C),mul_nonneg (exp_pos (3*C)).le (Nat.cast_nonneg (α:=ℝ) n)]

theorem grid_mesh_log (G : PathLaw stationary) {C : ℝ} (cp : 0 < C)
    (bound : GridContinuumEstimate G C) {n : ℕ} (np : 0 < n) (ne : Even n)
    {h t : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) (tp : 1 ≤ t) (len : n*h = t)
    (size : 2*t^2*h = 1) (lo : exp (-t) ≤ survival G.samples G.μ t) :
    -log (survival G.samples G.μ t) ≤ t*jumpRate h +
      (log 16 + 2*log (exp (3*C)+C) + 3*log ((n:ℝ)+2))/2 := by
  have H := log_le_log (grid_price_pos G n hp)
    (grid_mesh_price G cp bound hp hh tp len size lo)
  rw [log_mul (by positivity) ((exp_pos _).trans_le lo).ne',
    log_mul (by positivity) (by positivity)] at H
  have L := (grid_log_bounds G np ne hp).2
  have B := mul_le_mul_of_nonneg_left (jumpEntropy_bound hp hh n) (Nat.cast_nonneg (α:=ℝ) n)
  rw [show (n:ℝ)*(2*h*jumpRate h) = 2*t*jumpRate h by rw [←len]; ring] at B
  linarith

#print axioms grid_mesh_log
end KiwiLean.R033
