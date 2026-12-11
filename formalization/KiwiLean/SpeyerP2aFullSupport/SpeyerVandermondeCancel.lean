module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open MvPolynomial
open scoped BigOperators
variable {I K : Type*} [LinearOrder I] [Field K]

def collapse (i j k : I) := if k=i then j else k

noncomputable def edgeFactor (a : I × I) : MvPolynomial I K := X a.1 - X a.2

theorem edgeFactor_dvd_sub_collapse (i j : I) (P : MvPolynomial I K) :
    edgeFactor (i,j) ∣ P - rename (collapse i j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,show p+q-((rename (collapse i j)) p+(rename (collapse i j)) q) =
        (p-rename (collapse i j) p)+(q-rename (collapse i j) q) by abel]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul,rename_X]
    have hk : edgeFactor (i,j) ∣ (X k - X (collapse i j k) : MvPolynomial I K) := by
      by_cases h : k=i
      · subst k
        simp [collapse,edgeFactor]
      · simp [collapse,h]
    rw [show p*X k-rename (collapse i j) p*X (collapse i j k) =
      (p-rename (collapse i j) p)*X k+rename (collapse i j) p*(X k-X (collapse i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hk _)

theorem collapse_only_identifies_pair {i j k l : I}
    (hij : i<j) (hkl : k<l) (hne : (k,l) ≠ (i,j)) :
    collapse i j k ≠ collapse i j l := by
  intro h
  by_cases hk : k=i <;> by_cases hl : l=i
  · exact hkl.ne (hk.trans hl.symm)
  · simp [collapse,hk,hl] at h
    exact hne (Prod.ext hk h.symm)
  · simp [collapse,hk,hl] at h
    rw [h,hl] at hkl
    exact hij.not_gt hkl
  · simp [collapse,hk,hl,hkl.ne] at h

theorem rename_edgeFactor_ne {a b : I × I} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (hne : b ≠ a) :
    rename (collapse a.1 a.2) (edgeFactor (K:=K) b) ≠ 0 := by
  rw [edgeFactor,map_sub,rename_X,rename_X,sub_ne_zero]
  intro h
  exact collapse_only_identifies_pair ha hb hne (MvPolynomial.X_injective h)

theorem product_edgeFactor_dvd (S : Finset (I×I)) (P : MvPolynomial I K)
    (hS : ∀ a ∈ S, a.1 < a.2) (hP : ∀ a ∈ S, rename (collapse a.1 a.2) P = 0) :
    (∏ a ∈ S,edgeFactor a) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert a S ha ih =>
    have hS' b (hb : b ∈ S) := hS b (Finset.mem_insert_of_mem hb)
    obtain ⟨Q,hQ⟩ := ih P hS' (fun b hb => hP b (Finset.mem_insert_of_mem hb))
    have hz := hP a (Finset.mem_insert_self _ _)
    rw [hQ,map_mul,map_prod] at hz
    have hreg : (∏ b ∈ S, rename (collapse a.1 a.2) (edgeFactor (K:=K) b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun b hb => rename_edgeFactor_ne
        (hS a (Finset.mem_insert_self _ _)) (hS' b hb) (fun h => ha (h ▸ hb)))
    have he := edgeFactor_dvd_sub_collapse a.1 a.2 Q
    rw [(mul_eq_zero.mp hz).resolve_left hreg, sub_zero] at he
    obtain ⟨T,hT⟩ := he
    refine ⟨T,?_⟩
    rw [Finset.prod_insert ha,hQ,hT]
    ring

theorem quotient_is_constant_if_degree_bounded (D P : MvPolynomial I K)
    (hD : D ≠ 0) (hdiv : D ∣ P) (hdeg : ∀ i, P.degreeOf i ≤ D.degreeOf i) :
    ∃ c : K, P = C c * D := by
  obtain ⟨Q,hQ⟩ := hdiv
  by_cases hz : Q=0
  · exact ⟨0,by simp [hQ,hz]⟩
  have hc : Q.vars = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have hdeg' := hdeg i
    rw [hQ,degreeOf_mul_eq hD hz] at hdeg'
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (by omega)
  exact ⟨Q.coeff 0,by rw [hQ, ← (vars_eq_empty_iff_eq_C.mp hc),mul_comm]⟩

#print axioms product_edgeFactor_dvd
#print axioms quotient_is_constant_if_degree_bounded

theorem product_edgeFactor_nonzero (S : Finset (I×I))
    (hS : ∀ a ∈ S, a.1 < a.2) : (∏ a ∈ S, edgeFactor (K:=K) a) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
  rw [edgeFactor,sub_ne_zero]
  exact fun H => (hS a ha).ne (MvPolynomial.X_injective H)

theorem commonDen_constant (S : Finset (I×I)) (P : MvPolynomial I K)
    (hS : ∀ a ∈ S, a.1 < a.2) (hP : ∀ a ∈ S, rename (collapse a.1 a.2) P = 0)
    (hdeg : ∀ i, P.degreeOf i ≤ (∏ a ∈ S, edgeFactor (K:=K) a).degreeOf i) :
    ∃ c : K, P = C c * ∏ a ∈ S, edgeFactor a :=
  quotient_is_constant_if_degree_bounded _ P (product_edgeFactor_nonzero S hS)
    (product_edgeFactor_dvd S P hS hP) hdeg

theorem degreeOf_commonDen_term {D A B P : MvPolynomial I K} (hD : D ≠ 0)
    (hfactor : D = A*B) (hP : ∀ i, P.degreeOf i ≤ A.degreeOf i) (i : I) :
    (P*B).degreeOf i ≤ D.degreeOf i := by
  have ha : A ≠ 0 := fun h => hD (by simp [hfactor,h])
  have hb : B ≠ 0 := fun h => hD (by simp [hfactor,h])
  by_cases hp : P=0
  · simp [hp]
  · rw [hfactor,degreeOf_mul_eq hp hb,degreeOf_mul_eq ha hb]
    exact Nat.add_le_add_right (hP i) _

/-- Pair a term and its opposite term after collapsing one pair of variables.
Zero-contributing terms may be fixed. The remaining pairing need not be
fixed-point-free as long as it respects the signed identities. -/
theorem sum_collapse_zero_of_involution {A : Type*} [Fintype A]
    (i j : I) (α : A ≃ A) (p : A → MvPolynomial I K)
    (hpair : ∀ a, rename (collapse i j) (p (α a)) = -rename (collapse i j) (p a))
    [CharZero K] : rename (collapse i j) (∑ a,p a) = 0 := by
  rw [map_sum]
  let g (a : A) := rename (collapse i j) (p a)
  change ∑ a,g a = 0
  have hG : (∑ a,g a) = -∑ a,g a := by
    calc
      _ = ∑ a,g (α a) := (α.sum_comp g).symm
      _ = _ := by simp only [g,hpair,Finset.sum_neg_distrib]
  have hTwo : (2 : MvPolynomial I K) ≠ 0 := by norm_num
  have hz : (2 : MvPolynomial I K) * (∑ a,g a) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hG
  exact (mul_eq_zero.mp hz).resolve_left hTwo

#print axioms commonDen_constant
#print axioms sum_collapse_zero_of_involution
end KiwiLean.Speyer.Structure
