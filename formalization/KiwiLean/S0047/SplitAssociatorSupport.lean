import KiwiLean.S0047.SplitAssociator
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! The sign intertwiner trace is supported only at the physical split
conjugacy classes, with the original fixed-point count retained. -/
namespace KiwiLean.S0047.Assoc
open OAI.Saxl Equiv Equiv.Perm
noncomputable section

def distinctOdd {n : ℕ} (u : Multiset ℕ) : Prop :=
  (∀ c∈u,Odd c) ∧ n≤u.sum+1 ∧ ∀ i,u.count i≤1

def traceRead {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (Perm (Fin n)) V} (J : SignedInvolution ρ) (g : Perm (Fin n)) :=
  LinearMap.trace ℂ V (J.op*ρ g)

theorem read_zero_by_odd_centralizer {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm (Fin n)) V}
    (J : SignedInvolution ρ) (g h : Perm (Fin n)) (odd : signC h=-1)
    (comm : h*g=g*h) : traceRead J g=0 := by
  let A:=ρ h
  let B:=ρ h⁻¹
  let T:=J.op*ρ g
  have ab : A*B=1 := by dsimp only [A,B];rw [←map_mul,mul_inv_cancel,map_one]
  have ba : B*A=1 := by dsimp only [A,B];rw [←map_mul,inv_mul_cancel,map_one]
  have ac : ρ g*A=A*ρ g := by dsimp only [A];rw [←map_mul,←map_mul,comm]
  have ja : J.op*A=-(A*J.op) := by
    ext x
    change J.op (ρ h x) = -(ρ h (J.op x))
    rw [J.signed,odd,neg_one_smul]
  have anti : T*A=-(A*T) := by
    change (J.op*ρ g)*A=-(A*(J.op*ρ g))
    rw [mul_assoc,ac,←mul_assoc,ja,neg_mul,mul_assoc]
  have p : LinearMap.trace ℂ V T = -(LinearMap.trace ℂ V T) := by
    calc
      _ = LinearMap.trace ℂ V ((T*A)*B) := by rw [mul_assoc,ab,mul_one]
      _ = -LinearMap.trace ℂ V ((A*T)*B) := by rw [anti,neg_mul,map_neg]
      _ = -LinearMap.trace ℂ V (B*(A*T)) := by rw [LinearMap.trace_mul_comm]
      _ = _ := by rw [←mul_assoc,ba,one_mul]
  change LinearMap.trace ℂ V T=0
  linear_combination p/2

theorem read_split_only {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm (Fin n)) V}
    (J : SignedInvolution ρ) (g : Perm (Fin n)) (outside : ¬distinctOdd (n:=n) g.cycleType) :
    traceRead J g=0 := by
  have no : ¬Subgroup.centralizer ({g} : Set (Perm (Fin n)))≤alternatingGroup (Fin n) := by
    intro inc
    exact outside (by simpa only [distinctOdd,Fintype.card_fin] using Equiv.Perm.centralizer_le_alternating_iff.mp inc)
  change ¬∀ x, x∈Subgroup.centralizer ({g}:Set (Perm (Fin n))) → x∈alternatingGroup (Fin n) at no
  push Not at no
  obtain ⟨h,hh,ho⟩:=no
  apply read_zero_by_odd_centralizer J g h
  · have ne : h.sign ≠ 1 := ho
    have E : h.sign = -1 := (Int.units_eq_one_or _).resolve_left ne
    simp [signC_def,E]
  · exact Subgroup.mem_centralizer_singleton_iff.mp hh

#print axioms read_split_only
end
end KiwiLean.S0047.Assoc
