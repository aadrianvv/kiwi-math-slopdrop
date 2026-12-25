import KiwiLean.R007.ExactSixRealMarks
/-! An early pair with its two true centered wing areas in a bounded
box cannot have arbitrarily large positive slope tolerance. The
terminal low cut sees their exact uncentered difference. Thus a boxed
lower bound needs no extra clipping or upper-tail estimate on slope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem terminal_low_tolerance {L:ℕ}(lp:0<L)(x:ArrayPair L):
    cutTolerance lp (contrastRow x) *(L:ℝ)≤(earlyEnd x.1 x.2:ℝ):=by
  have closeCut(v:Fin L→ℕ):cappedMass L v=arrayMass v:=by
    unfold cappedMass arrayMass
    apply Finset.sum_congr rfl;intro i _
    rw [min_eq_right (by have p:=i.isLt;omega)]
  have H:=(tolerance_ge_iff lp (contrastRow x) _).mp le_rfl L le_rfl
  simpa only[contrast_cut,closeCut,earlyEnd] using H

theorem boxed_true_tolerance {M a R:ℝ}(mp:0<M)(ap:0<a){L:ℕ}(lp:0<L)(size:a*M≤(L:ℝ))
    (x:ArrayPair L)(pos:0≤cutTolerance lp (contrastRow x))
    (h₁:|centeredWingMark M mp x.1|≤R)(h₂:|centeredWingMark M mp x.2|≤R):
    0≤(normalizedLowTriple M mp lp x).1 ∧ (normalizedLowTriple M mp lp x).1≤2*R/a:=by
  let v:=cutTolerance lp (contrastRow x)
  let s:=sqrt M
  have sp:0<s:=sqrt_pos.mpr mp
  have H:(earlyEnd x.1 x.2:ℝ)/(M*s)≤2*R:=by
    rw [true_low_contrast_coords M mp]
    linarith only[(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  have F:v*(a*M)≤(earlyEnd x.1 x.2:ℝ):=(mul_le_mul_of_nonneg_left size pos).trans (terminal_low_tolerance lp x)
  have G:(earlyEnd x.1 x.2:ℝ)≤(2*R)*(M*s):=(div_le_iff₀ (mul_pos mp sp)).mp H
  refine ⟨div_nonneg pos sp.le,?_⟩
  change v/s≤2*R/a
  apply (le_div_iff₀ ap).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ sp]
  apply (mul_le_mul_iff_left₀ mp).mp
  calc
    (v*a)*M = v*(a*M):=mul_assoc _ _ _
    _ ≤ (2*R)*(M*s):=F.trans G
    _ = (2*R*s)*M:=by ring
#print axioms boxed_true_tolerance
end KiwiLean.R007.BlockFourier.MacroBridge
