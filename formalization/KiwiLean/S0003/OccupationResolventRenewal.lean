import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Genuine variational resolvents satisfy the *right* last-inspection
renewal identity. Uniqueness uses a strict geometric contraction and does not
postulate a Feynman--Kac semigroup or invert its generator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
variable {H J :Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J]

theorem variational_last_inspection (rate n:ℝ) (K:Submodule ℝ H)
    (E:K→K→ℝ) (es:∀u v,E u v=E v u)
    (B S D:H→L[ℝ] H) (L:H→L[ℝ] J)
    (br:∀f,B f∈K) (sr:∀f,S f∈K)
    (ss:∀f g,⟪S f,g⟫=⟪f,S g⟫)
    (mask:∀u v,⟪u,D v⟫+⟪L u,L v⟫=⟪u,v⟫)
    (free:∀(f:H)(v:K),(rate+n)*⟪B f,(v:H)⟫+E ⟨B f,br f⟩ v=⟪f,(v:H)⟫)
    (penal:∀(f:H)(v:K),rate*⟪S f,(v:H)⟫+E ⟨S f,sr f⟩ v+
      n*⟪L (S f),L (v:H)⟫=⟪f,(v:H)⟫) (g:H) :
    S g=B g+n • S (D (B g)) := by
  apply ext_inner_left ℝ
  intro f
  rw [inner_add_right,real_inner_smul_right,←ss,←ss]
  have h:=free g ⟨S f,sr f⟩
  have p:=penal f ⟨B g,br g⟩
  rw [es ⟨B g,br g⟩ ⟨S f,sr f⟩,real_inner_comm (S f) (B g),real_inner_comm (S f) g] at h
  have m:=mask (S f) (B g)
  change rate*⟪S f,B g⟫+E ⟨S f,sr f⟩ ⟨B g,br g⟩+n*⟪L (S f),L (B g)⟫=⟪f,B g⟫ at p
  linarith only [h,p,congrArg (fun x:ℝ=>n*x) m]

theorem inspection_resolvent_unique (rate n:ℝ) (lp:0<rate) (nn:0≤n)
    (B D S T:H→L[ℝ] H) (bc:‖B‖≤(rate+n)⁻¹) (dc:‖D‖≤1)
    (s:∀f,S f=B f+n • S (D (B f))) (t:∀f,T f=B f+n • T (D (B f))) : S=T := by
  let V:=S-T
  have step (f:H):V f=n • V (D (B f)) := by
    change S f-T f=n • (S (D (B f))-T (D (B f)))
    rw [s f,t f,smul_sub]
    abel
  have denom:0<rate+n:=add_pos_of_pos_of_nonneg lp nn
  have ratio:n*(rate+n)⁻¹<1:=by
    rw [←div_eq_mul_inv,div_lt_one denom]
    linarith
  have mulbound : ‖V‖≤(n*(rate+n)⁻¹)*‖V‖ := by
    apply V.opNorm_le_bound (by positivity)
    intro f
    have d:‖D (B f)‖≤‖B f‖:=(D.le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right dc (norm_nonneg (B f)))
    have b:‖B f‖≤(rate+n)⁻¹*‖f‖:=(B.le_opNorm f).trans (mul_le_mul_of_nonneg_right bc (norm_nonneg f))
    rw [step f,norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    calc
      _ ≤ n*(‖V‖*((rate+n)⁻¹*‖f‖)) :=
        mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (d.trans b) (norm_nonneg V))) nn
      _ = _ := by ring
  have zv:‖V‖=0 := by
    by_contra nz
    exact (not_lt_of_ge mulbound) (by simpa only [one_mul] using mul_lt_mul_of_pos_right ratio (lt_of_le_of_ne (norm_nonneg V) (Ne.symm nz)))
  exact sub_eq_zero.mp (norm_eq_zero.mp zv : V=0)

theorem inspection_free_norm (l:ℝ) (lp:0<l) (B:H→L[ℝ] H)
    (positive_energy:∀f,l*‖B f‖^2≤⟪f,B f⟫) : ‖B‖≤l⁻¹ := by
  apply B.opNorm_le_bound (inv_nonneg.mpr lp.le)
  intro f
  by_cases z:‖B f‖=0
  · rw [z];positivity
  · have bp:0<‖B f‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    have h := (positive_energy f).trans (real_inner_le_norm f (B f))
    have mul : (l*‖B f‖)*‖B f‖ ≤ ‖f‖*‖B f‖ := by simpa only [pow_two,mul_assoc] using h
    have k : l*‖B f‖ ≤ ‖f‖ := le_of_mul_le_mul_right mul bp
    calc ‖B f‖ ≤ ‖f‖/l := (le_div_iff₀ lp).2 (by simpa only [mul_comm ‖B f‖ l] using k)
         _ = l⁻¹*‖f‖ := div_eq_inv_mul _ _

#print axioms variational_last_inspection
#print axioms inspection_resolvent_unique
#print axioms inspection_free_norm
end KiwiLean.S0003
