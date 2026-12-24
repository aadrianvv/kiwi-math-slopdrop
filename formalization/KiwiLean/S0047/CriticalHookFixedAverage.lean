import KiwiLean.S0047.CriticalHookSlotModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A class-function pairing on the induced slot character equals the pairing
on the subgroup fixing zero. Both averages refer to the literal permutations. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

@[simp] lemma hop_mul_self {r:ℕ} (j:Fin (r+1)) : hop j*hop j=1 := by
  simpa only [hop_inv] using mul_inv_cancel (hop j)

lemma liftZero_injective {r:ℕ} : Function.Injective (@liftZero r) := by
  intro p q eq
  have E:=congrArg (fun g:Equiv.Perm (Fin (r+1)) => (Equiv.Perm.decomposeFin g).2) eq
  simpa [liftZero] using E

def fixedBySlot {r:ℕ} (j:Fin (r+1)) : Equiv.Perm (Fin r) ≃ {g:Equiv.Perm (Fin (r+1)) // g j=j} where
  toFun a:=⟨hop j*liftZero a*hop j,by simp⟩
  invFun g:=cross g.val j
  left_inv a:=by
    change cross (hop j*liftZero a*hop j) j=a
    apply liftZero_injective
    apply mul_left_cancel (a:=hop j)
    have E:=cross_lift (hop j*liftZero a*hop j) j
    have H:(hop j*liftZero a*hop j) j=j := by simp
    rw [H] at E
    rw [E,mul_assoc (hop j*liftZero a),hop_mul_self,mul_one]
  right_inv g:=by
    apply Subtype.ext
    change hop j*liftZero (cross g.val j)*hop j=g.val
    have H:=cross_lift g.val j
    rw [g.property] at H
    rw [H,mul_assoc,hop_mul_self,mul_one]

theorem fixed_slot_sum {r:ℕ} (A:Equiv.Perm (Fin (r+1))→ℂ)
    (inv:∀j g,A (hop j*g*hop j)=A g) (f:Equiv.Perm (Fin r)→ℂ) (j:Fin (r+1)) :
    (∑g:Equiv.Perm (Fin (r+1)), (if g j=j then f (cross g j) else 0)*A g)=
      ∑a:Equiv.Perm (Fin r), f a*A (liftZero a) := by
  let C (g:Equiv.Perm (Fin (r+1))) := f (cross g j)*A g
  let e:=fixedBySlot j
  calc
    _ = ∑g:Equiv.Perm (Fin (r+1)),if g j=j then C g else 0 := by
      apply Finset.sum_congr rfl;intro g _
      by_cases h:g j=j <;> simp [h,C]
    _ = ∑g:{g:Equiv.Perm (Fin (r+1)) // g j=j},C g.val := by
      rw [←Finset.sum_filter]
      simpa using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) C (p:=fun g=>g j=j)).symm
    _ = _ := by
      rw [←Equiv.sum_comp e (fun g:{g:Equiv.Perm (Fin (r+1)) // g j=j}=>C g.val)]
      apply Finset.sum_congr rfl;intro a _
      change f (e.symm (e a))*A (hop j*liftZero a*hop j)=_
      rw [e.symm_apply_apply,inv]

theorem normalized_fixed_slot_sum {r:ℕ} (A:Equiv.Perm (Fin (r+1))→ℂ)
    (inv:∀j g,A (hop j*g*hop j)=A g) (f:Equiv.Perm (Fin r)→ℂ) :
    ((r+1).factorial:ℂ)⁻¹*(∑g:Equiv.Perm (Fin (r+1)),
        (∑j:Fin (r+1),if g j=j then f (cross g j) else 0)*A g)=
      (r.factorial:ℂ)⁻¹*(∑a:Equiv.Perm (Fin r),f a*A (liftZero a)) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fixed_slot_sum A inv f]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ]
  push_cast
  field_simp

#print axioms fixed_slot_sum
#print axioms normalized_fixed_slot_sum
end
end KiwiLean.S0047.CriticalHook
