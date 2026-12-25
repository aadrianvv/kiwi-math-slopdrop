import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
/-! # One expansion brackets a continuum of nearby angular markings -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
def expandAngles (a : Fin 3 → ℝ) (d : ℝ) : Fin 3 → ℝ := ![a 0+d,a 1-d,a 2+d]
def wobble (g h : ℝ) : ℝ := min (h/4) (g/8)
theorem wobble_pos {g h : ℝ} (gp : 0<g) (hp : 0<h) : 0<wobble g h :=
  lt_min (div_pos hp (by norm_num)) (div_pos gp (by norm_num))
theorem wobble_double {g h : ℝ} (hp : 0≤h) : 2*wobble g h ≤ h := by
  have cmp : wobble g h ≤ h/4 := min_le_left .. 
  linarith only [cmp,hp]
theorem expanded_gaps {g d T : ℝ} (dp : 0≤d) (small : d≤g/8)
    (a : Fin 3 → ℝ) (ap : 0≤a 0) (op : a 1≤a 2) (gap : g≤a 1-a 0) (endgap : g≤T-a 2) :
    let b := expandAngles a d
    0≤b 0 ∧ b 1≤b 2 ∧ g/2≤b 1-b 0 ∧ g/2≤T-b 2 := by
  change 0 ≤ a 0+d ∧ a 1-d ≤ a 2+d ∧ g/2≤(a 1-d)-(a 0+d) ∧ g/2≤T-(a 2+d)
  exact ⟨add_nonneg ap dp,by linarith only [op,dp],by linarith only [small,dp,gap],
    by linarith only [small,dp,endgap]⟩
theorem nested_angles {a c : Fin 3 → ℝ} {d h : ℝ} (dp : 0≤d) (dh : 2*d≤h)
    (near : ∀ i, |c i-a i|≤d) :
    let b := expandAngles a d
    0≤h ∧ b 0-h ≤ c 0 ∧ c 0 ≤ b 0 ∧
      b 1 ≤ c 1 ∧ c 1 ≤ b 1+h ∧ b 2-h ≤ c 2 ∧ c 2 ≤ b 2 := by
  change 0≤h ∧ a 0+d-h ≤ c 0 ∧ c 0≤a 0+d ∧ a 1-d≤c 1 ∧ c 1≤a 1-d+h ∧
    a 2+d-h≤c 2 ∧ c 2≤a 2+d
  obtain ⟨l0,r0⟩ := abs_le.mp (near 0)
  obtain ⟨l1,r1⟩ := abs_le.mp (near 1)
  obtain ⟨l2,r2⟩ := abs_le.mp (near 2)
  exact ⟨by linarith only [dp,dh],by linarith only [dh,l0],by linarith only [r0],
    by linarith only [l1],by linarith only [dh,r1],by linarith only [dh,l2],by linarith only [r2]⟩
theorem self_near {d:ℝ} (dp : 0≤d) (a:Fin 3 → ℝ) : ∀ i, |a i-a i|≤d := by simp [dp]
theorem three_errors_lt {ep : ℝ} (eps : 0<ep) {x : Fin 3 → ℝ} (xsmall : ∀ i, x i≤ep/8) :
    ∑ i,x i < ep := by
  calc _ ≤ ∑ _ : Fin 3,ep/8 := Finset.sum_le_sum fun i _ => xsmall i
       _ < ep := by simp; linarith only [eps]
#print axioms expanded_gaps
#print axioms nested_angles
end KiwiLean.R404.RingTransfer
