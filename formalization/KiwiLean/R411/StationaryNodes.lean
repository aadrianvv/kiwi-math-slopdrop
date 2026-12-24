import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stationarity in the nodal interpolation formula

Divide (7) by the root product. Its constant coefficient disappears
on differentiation, while the ith nodal term contributes the square
of a single rational function. No simplicity or spacing estimate is
needed for this cancellation before the first root.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Filter Finset
open scoped Topology

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {a r t : ℝ} {Y w : ℝ → ℝ}

def Q (u : ι → ℝ) (t : ℝ) := ∏ i, (1-t/u i)
def psi (u : ι → ℝ) (t : ℝ) := ∑ i, 1/(u i-t)

theorem positive (ht : 0 ≤ t) (hu : ∀ i, t < u i) : 0 < Q u t := by
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((div_lt_one (ht.trans_lt (hu i))).mpr (hu i))

theorem derivative (ht : 0 ≤ t) (hu : ∀ i, t < u i) :
    HasDerivAt (Q u) (-psi u t * Q u t) t := by
  classical
  have aux (s : Finset ι) :
      HasDerivAt (fun x : ℝ => ∏ i ∈ s, (1-x/u i))
        (-(∑ i ∈ s, 1/(u i-t)) * ∏ i ∈ s, (1-t/u i)) t := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasDerivAt_const t (1:ℝ))
    | @insert i s hi ih =>
      have up := ht.trans_lt (hu i)
      have dp := sub_pos.mpr (hu i)
      simp only [prod_insert hi,sum_insert hi]
      have h := (((hasDerivAt_id' t).div_const (u i)).const_sub 1).mul ih
      convert h using 1
      field_simp
      ring
  exact aux univ

def ratio (u c : ι → ℝ) (a r : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  a - (∑ i, c i * (t * u i / (u i-t))) - t*w t/r

/-- The derivative identity for the divided form of (7). -/
theorem stationary {w' : ℝ} (ht : 0 ≤ t) (hu : ∀ i, t < u i)
    (hy : HasDerivAt Y 0 t) (hw : HasDerivAt w w' t)
    (interp : (fun x => Y x / Q u x) =ᶠ[𝓝 t] ratio u c a r w) :
    Y t * psi u t / Q u t =
      -(∑ i, c i * (u i / (u i-t))^2) - (w t + t*w')/r := by
  have term (i : ι) :
      HasDerivAt (fun x : ℝ => c i * (x * u i / (u i-x)))
        (c i * (u i / (u i-t))^2) t := by
    have dp := sub_pos.mpr (hu i)
    have h := (((hasDerivAt_id' t).mul_const (u i)).div
      ((hasDerivAt_id' t).const_sub (u i)) dp.ne').const_mul (c i)
    convert h using 1
    field_simp
    ring
  have summ := HasDerivAt.fun_sum (u := (univ : Finset ι)) (fun i _ => term i)
  have rhs := (summ.const_sub a).sub (((hasDerivAt_id' t).mul hw).div_const r)
  have qp := positive ht hu
  have lhs := (hy.div (derivative ht hu) qp.ne').congr_of_eventuallyEq interp.symm
  have eq := lhs.unique rhs
  simp only [zero_mul,zero_sub,one_mul] at eq
  rw [← eq]
  field_simp

#print axioms derivative
#print axioms stationary
end KiwiLean.R411.Nodes
