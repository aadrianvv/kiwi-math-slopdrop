import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Set Filter Complex
open scoped OnePoint Topology ComplexConjugate
noncomputable section

/-- Literal two-coordinate stereographic read, with a prescribed north pole. -/
def chordalFinite (z:ℂ) : ℂ×ℝ :=
  ((2/(1+normSq z):ℝ) • z,(normSq z-1)/(1+normSq z))

def chordalReciprocal (z:ℂ) : ℂ×ℝ :=
  ((2/(1+normSq z):ℝ) • conj z,(1-normSq z)/(1+normSq z))

def chordalRead (z:OnePoint ℂ) : ℂ×ℝ := z.elim (0,1) chordalFinite

private theorem denom_pos (z:ℂ) : 0<1+normSq z := by linarith [normSq_nonneg z]

theorem chordalFinite_continuous : Continuous chordalFinite := by
  have C : Continuous (fun z:ℂ => 1+normSq z) := continuous_const.add continuous_normSq
  exact ((continuous_const.div C (fun z=>(denom_pos z).ne')).smul continuous_id).prodMk
    ((continuous_normSq.sub continuous_const).div C (fun z=>(denom_pos z).ne'))

theorem chordalReciprocal_continuous : Continuous chordalReciprocal := by
  have C : Continuous (fun z:ℂ => 1+normSq z) := continuous_const.add continuous_normSq
  exact ((continuous_const.div C (fun z=>(denom_pos z).ne')).smul continuous_conj).prodMk
    ((continuous_const.sub continuous_normSq).div C (fun z=>(denom_pos z).ne'))

theorem chordal_inverse (z:ℂ) (hz:z≠0) : chordalFinite z⁻¹=chordalReciprocal z := by
  have p : 0<normSq z := normSq_pos.mpr hz
  have j : normSq z⁻¹=(normSq z)⁻¹ := by simp
  have e : z⁻¹=(normSq z)⁻¹ • conj z := by
    rw [Complex.inv_def]
    simp [Algebra.smul_def,mul_comm]
  apply Prod.ext
  · change (2/(1+normSq z⁻¹):ℝ) • z⁻¹=(2/(1+normSq z):ℝ) • conj z
    rw [j,e,smul_smul]
    congr 1
    field_simp [p.ne', (denom_pos z).ne']
    ; ring
  · change (normSq z⁻¹-1)/(1+normSq z⁻¹)=(1-normSq z)/(1+normSq z)
    rw [j]
    field_simp [p.ne', (denom_pos z).ne']
    ; ring

theorem chordalFinite_injective : Function.Injective chordalFinite := by
  intro z w e
  have H := congrArg Prod.snd e
  change (normSq z-1)/(1+normSq z)=(normSq w-1)/(1+normSq w) at H
  have hn : normSq z=normSq w := by
    apply (div_eq_div_iff (denom_pos z).ne' (denom_pos w).ne').mp at H
    nlinarith
  have F := congrArg Prod.fst e
  change (2/(1+normSq z):ℝ) • z=(2/(1+normSq w):ℝ) • w at F
  rw [←hn] at F
  exact (smul_right_injective ℂ (show (2/(1+normSq z):ℝ)≠0 from div_ne_zero (by norm_num) (denom_pos z).ne')) F
theorem chordalFinite_ne_north (z:ℂ) : chordalFinite z≠(0,1) := by
  intro h
  have H := congrArg Prod.snd h
  change (normSq z-1)/(1+normSq z)=1 at H
  rw [div_eq_iff (denom_pos z).ne'] at H
  linarith

theorem chordalRead_injective : Function.Injective chordalRead := by
  intro x y he
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · rfl
  · exact False.elim (chordalFinite_ne_north _ he.symm)
  · exact False.elim (chordalFinite_ne_north _ he)
  · exact congrArg ((↑):ℂ→OnePoint ℂ) (chordalFinite_injective he)

#print axioms chordal_inverse
#print axioms chordalRead_injective
end
end KiwiLean.R405
