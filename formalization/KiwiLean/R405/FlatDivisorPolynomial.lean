import KiwiLean.R405.ActualSphericalComposition
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Field
/-! # Exact algebra of the flat orbifold differential in the affine chart
All zeros are counted with their actual orders. The mark at infinity
contributes the constant 1 on the source and the actual denominator Q
on pullback. This avoids any assumption that infinity is unmarked. -/
namespace KiwiLean.R405.FlatDifferential
open Set Filter Function Topology Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

def factor (w:S):ℂ[X]:=w.elim 1 (fun t=>X-C t)
def word (T:Finset S) (a:S→ℕ) (f:S→ℂ[X]):ℂ[X]:=∏w∈T,(f w)^(a w)
def debit (N:ℕ) (u:S→ℕ) (w:S):ℕ:=N-N/u w

theorem word_nonzero {T:Finset S} {a:S→ℕ} {f:S→ℂ[X]} (nz:∀w,f w≠0):word T a f≠0:=
  Finset.prod_ne_zero_iff.mpr fun w _=>pow_ne_zero _ (nz w)
theorem factor_nonzero (w:S):factor w≠0:=by
  cases w using OnePoint.rec with
  | infty=>exact one_ne_zero
  | coe w=>exact X_sub_C_ne_zero _

theorem word_root_order (T:Finset S) (a:S→ℕ) (f:S→ℂ[X]) (nz:∀w,f w≠0) (z:ℂ):
    (word T a f).rootMultiplicity z=∑w∈T,a w*(f w).rootMultiplicity z:=by
  classical
  have powOrd (A:ℂ[X]) (ne:A≠0) (k:ℕ):(A^k).rootMultiplicity z=k*A.rootMultiplicity z:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ne) ne),ih,Nat.succ_mul]
  induction T using Finset.induction_on with
  | empty=>simp [word]
  | insert w T hw ih=>
    rw [word,Finset.prod_insert hw]
    change (f w^(a w)*word T a f).rootMultiplicity z=_
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero (a w) (nz w)) (word_nonzero (T:=T) (a:=a) nz)),
      powOrd _ (nz w),ih,Finset.sum_insert hw]

theorem supported_word_order (T:Finset S) (a:S→ℕ) (off:∀w,w∉T→a w=0)
    (f:S→ℂ[X]) (nz:∀w,f w≠0) (z:ℂ) (v:S) (k:ℕ)
    (loc:∀w,w=v→(f w).rootMultiplicity z=k)
    (away:∀w,w≠v→(f w).rootMultiplicity z=0):
    (word T a f).rootMultiplicity z=a v*k:=by
  classical
  rw [word_root_order _ _ _ nz]
  rw [Finset.sum_eq_single v]
  · rw [loc _ rfl]
  · intro w _ ne;simp [away _ ne]
  · intro miss;simp [off v miss]

theorem same_orders_constant (A B:ℂ[X]) (nonA:A≠0) (nonB:B≠0)
    (ords:∀z:ℂ,A.rootMultiplicity z=B.rootMultiplicity z):
    ∃c:ℂ,c≠0 ∧ A=C c*B:=by
  classical
  have roots:A.roots=B.roots:=Multiset.ext.mpr fun z=>by
    simpa only [Polynomial.count_roots] using ords z
  have nz:B.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr nonB
  refine ⟨A.leadingCoeff/B.leadingCoeff,div_ne_zero (leadingCoeff_ne_zero.mpr nonA) nz,?_⟩
  calc A=C A.leadingCoeff*(B.roots.map (X-C ·)).prod:=by rw [←roots];exact (IsAlgClosed.splits A).eq_prod_roots
       _=C (A.leadingCoeff/B.leadingCoeff)*(C B.leadingCoeff*(B.roots.map (X-C ·)).prod):=by
         rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ nz]
       _=C (A.leadingCoeff/B.leadingCoeff)*B:=congrArg (C (A.leadingCoeff/B.leadingCoeff)*·)
         (IsAlgClosed.splits B).eq_prod_roots.symm

/-- Cone deficit balance, proved integrally (including nonuniform weights). -/
theorem flat_debit_balance (p:GenuineRationalPair) (u:S→ℕ) (N:ℕ) (pos:∀x,0<u x)
    (dv:∀x,u x∣N) (flat:∀x,u (p.f x)=p.e x*u x) (x:S):
    N*(p.e x-1)+debit N u x=debit N u (p.f x)*p.e x:=by
  have divs:N/u x=(N/u (p.f x))*p.e x:=by
    apply Nat.eq_of_mul_eq_mul_right (pos x)
    rw [Nat.div_mul_cancel (dv x),Nat.mul_assoc,←flat,Nat.div_mul_cancel (dv _)]
  have en:N≤N*p.e x:=Nat.le_mul_of_pos_right _ (p.epos x)
  have ul:N/u x≤N:=Nat.div_le_self _ _
  change N*(p.e x-1)+(N-N/u x)=(N-N/u (p.f x))*p.e x
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_right_distrib,←divs]
  omega

#print axioms word_root_order
#print axioms same_orders_constant
#print axioms flat_debit_balance
end
end KiwiLean.R405.FlatDifferential