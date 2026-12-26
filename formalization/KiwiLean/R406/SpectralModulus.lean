import KiwiLean.R406.SpectralData

/-! Closure of minimal exponential type under entire quotients, with
no normalization imposed at zero on the numerator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

def Small (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ z, ‖f z‖ ≤ exp (M + ε*‖z‖)

namespace Small

variable {f g : ℂ → ℂ}

lemma of_minimal (m : MinimalType f) : Small f := by
  intro ε ep
  obtain ⟨B,p,H⟩ := m ε ep
  refine ⟨‖f 0‖+B,by positivity,fun z => (H z).trans ?_⟩
  rw [add_assoc,exp_add ‖f 0‖]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith [add_one_le_exp ‖f 0‖]

lemma turn (m : Small f) (b : ℝ) : Small (fun z => f (rot b*z)) := by
  intro ε ep
  obtain ⟨B,p,H⟩ := m ε ep
  exact ⟨B,p,fun z => by simpa using H (rot b*z)⟩

lemma one : Small (fun _ => 1) := by
  intro ε ep
  exact ⟨1,one_pos,fun _ => by rw [norm_one];exact one_le_exp (by positivity)⟩

lemma mul (m : Small f) (n : Small g) : Small (fun z => f z * g z) := by
  intro ε ep
  obtain ⟨B,p,H⟩ := m (ε/2) (by positivity)
  obtain ⟨A,q,K⟩ := n (ε/2) (by positivity)
  refine ⟨B+A,by positivity,fun z => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (H z) (K z) (norm_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]
  ring_nf

lemma sub (m : Small f) (n : Small g) : Small (fun z => f z - g z) := by
  intro ε ep
  obtain ⟨B,p,H⟩ := m ε ep
  obtain ⟨A,q,K⟩ := n ε ep
  refine ⟨1+(B+A),by positivity,fun z => (norm_sub_le ..).trans ?_⟩
  rw [add_assoc,exp_add]
  have F := (H z).trans (exp_le_exp.mpr (by linarith :
    B+ε*‖z‖ ≤ B+A+ε*‖z‖))
  have G := (K z).trans (exp_le_exp.mpr (by linarith :
    A+ε*‖z‖ ≤ B+A+ε*‖z‖))
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (B+A+ε*‖z‖)).le]

lemma quotient (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (e : g 0 = 1) (m : Small (fun z => f z * g z)) (n : Small g) : Small f := by
  intro ε ep
  obtain ⟨B,p,H⟩ := m (ε/24) (by positivity)
  obtain ⟨A,q,K⟩ := n (ε/24) (by positivity)
  refine ⟨6*(B+A)+ε,by positivity,fun z => ?_⟩
  let R := 4*(1+‖z‖)
  let M := B+A+ε/24*R
  have rp : 0 < R := by unfold R;positivity
  have mp : 0 < M := by unfold M;positivity
  have lo : exp (-M) ≤ ‖g 0‖ := by rw [e,norm_one,exp_le_one_iff];linarith
  have F (x : ℂ) (hx : ‖x‖ = R) : ‖g x‖ ≤ exp M := by
    apply (K x).trans
    rw [hx,exp_le_exp]
    unfold M;linarith
  have G (x : ℂ) (hx : ‖x‖ = R) : ‖f x * g x‖ ≤ exp M := by
    apply (H x).trans
    rw [hx,exp_le_exp]
    unfold M;linarith
  exact (Disk.quotient df dg rp mp lo F G (z := z) (by unfold R;linarith)).trans
    (exp_le_exp.mpr (by unfold M R;linarith))

end Small
end SpectralData
end KiwiLean.R406
