import KiwiLean.R007.UnequalPairedPaths
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
/-! Exact finite interface used by the two-area decomposition. A physical
common-side contrast is replaced by a single measurable slope tolerance.
The longer wing's individual tail charges have opposite signs in the two
comparisons; no probabilistic independence after imposing size is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def slopeDomain (d:ℕ):Finset ℕ:=Finset.Icc 1 d
theorem slope_domain_nonempty {d:ℕ}(p:0<d):(slopeDomain d).Nonempty:=
  ⟨d,Finset.mem_Icc.mpr ⟨p,le_rfl⟩⟩
def cutTolerance {d:ℕ}(p:0<d)(x:Fin d→ℤ):ℝ:=
  (slopeDomain d).inf' (slope_domain_nonempty p) (fun k=>(cutOfContrast k x:ℝ)/(k:ℝ))

theorem tolerance_ge_iff {d:ℕ}(p:0<d)(x:Fin d→ℤ)(s:ℝ):
    s≤cutTolerance p x ↔ ∀k≤d,s*(k:ℝ)≤(cutOfContrast k x:ℝ):=by
  unfold cutTolerance
  rw [Finset.le_inf'_iff]
  constructor
  · intro H k kd
    by_cases q:k=0
    · subst k;simp [cutOfContrast]
    · have h:0<k:=Nat.pos_of_ne_zero q
      exact (le_div_iff₀ (show (0:ℝ)<k by exact_mod_cast h)).mp (H k (mem_Icc.mpr ⟨h,kd⟩))
  · intro H k hk
    have q:=Finset.mem_Icc.mp hk
    exact (le_div_iff₀ (by exact_mod_cast (show 0<k from q.1) : (0:ℝ)<k)).mpr (H k q.2)

theorem tolerance_terminal_upper {d:ℕ}(p:0<d)(x:Fin d→ℤ):
    cutTolerance p x≤(cutOfContrast d x:ℝ)/(d:ℝ):=by
  exact Finset.inf'_le _ (show d∈slopeDomain d from mem_Icc.mpr ⟨p,le_rfl⟩)

theorem driftSafe_exact_tolerances {d w:ℕ}(p:0<d)(z:SignedWings d)(t:ArrayPair w):
    driftSafe z t ↔ -((w:ℝ)+(tailCount t.1:ℝ))≤cutTolerance p z.1 ∧
                   (w:ℝ)+(tailCount t.2:ℝ)≤cutTolerance p z.2:=by
  rw [tolerance_ge_iff,tolerance_ge_iff]
  constructor
  · rintro ⟨A,B⟩
    constructor
    · intro k hk
      have W:0≤(cutOfContrast k z.1:ℝ)+(k:ℝ)*(w+tailCount t.1:ℝ):=by
        exact_mod_cast (show 0≤cutOfContrast k z.1+((k*(w+tailCount t.1):ℕ):ℤ) from A k hk)
      rw [neg_mul,mul_comm];linarith only [W]
    · intro k hk
      have W:0≤(cutOfContrast k z.2:ℝ)-(k:ℝ)*(w+tailCount t.2:ℝ):=by
        exact_mod_cast (show 0≤cutOfContrast k z.2-((k*(w+tailCount t.2):ℕ):ℤ) from B k hk)
      rw [mul_comm];linarith only [W]
  · rintro ⟨A,B⟩
    constructor
    · intro k hk
      have V:=A k hk
      rw [neg_mul,mul_comm] at V
      have W:0≤(cutOfContrast k z.1:ℝ)+(k:ℝ)*(w+tailCount t.1:ℝ):=by linarith only [V]
      change 0≤cutOfContrast k z.1+((k*(w+tailCount t.1):ℕ):ℤ)
      exact_mod_cast W
    · intro k hk
      have V:=B k hk
      rw [mul_comm] at V
      have W:0≤(cutOfContrast k z.2:ℝ)-(k:ℝ)*(w+tailCount t.2:ℝ):=by linarith only [V]
      change 0≤cutOfContrast k z.2-((k*(w+tailCount t.2):ℕ):ℤ)
      exact_mod_cast W

#print axioms tolerance_ge_iff
#print axioms driftSafe_exact_tolerances
end KiwiLean.R007.BlockFourier
