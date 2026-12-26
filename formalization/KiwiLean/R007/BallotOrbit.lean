import KiwiLean.R007.SignBallot
import KiwiLean.R007.NormalizedEndpoints
/-! Average over pointwise swaps of the two wing counts, retaining
the exact area, the side, and every unordered pair. Every nonnegative
reverse partial-sum path passes *all* conjugate-dominance cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

theorem safe_weighted {d:ℕ} (a:Fin d→ℤ) (x:ℤ) (b:Fin d→Bool) (H:safe a x b)
    (w:Fin d→ℤ) (u:ℤ) (U:0≤u) (W:∀i,0≤w i) (M:Antitone w) (C:∀i,w i≤u) :
    0≤x*u+∑i:Fin d,w i*signStep (a i) (b i) := by
  induction d generalizing x u with
  | zero=> simpa using mul_nonneg (safe_start a x b H) U
  | succ d ih =>
    have E:=ih (fun i=>a i.succ) (x+signStep (a 0) (b 0)) (fun i=>b i.succ) H.2
      (fun i=>w i.succ) (w 0) (W 0) (fun i=>W i.succ)
      (fun _ _ h=>M (Fin.succ_le_succ_iff.mpr h)) (fun i=>M (Fin.zero_le i.succ))
    rw [Fin.sum_univ_succ]
    have R:=mul_nonneg H.1 (sub_nonneg.mpr (C 0))
    nlinarith only [E,R]

def revDiff {d:ℕ} (v:ArrayPair d) (i:Fin d):ℤ:=(v.2 i.rev:ℤ)-(v.1 i.rev:ℤ)
def spins {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool):ArrayPair d :=
  (fun i=>if b i.rev then v.1 i else v.2 i,fun i=>if b i.rev then v.2 i else v.1 i)
theorem spins_involution {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool):spins (spins v b) b=v := by
  apply Prod.ext <;> funext i <;> cases e:b i.rev <;> simp [spins,e]
theorem spins_area {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool):sizeOfArrays d (spins v b)=sizeOfArrays d v := by
  unfold sizeOfArrays arrayMass
  rw [Nat.add_assoc,Nat.add_assoc,←sum_add_distrib,←sum_add_distrib]
  congr 1;apply sum_congr rfl;intro i _
  cases e:b i.rev <;> simp [spins,e,add_comm]
theorem spins_signed {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool) (i:Fin d):
    signStep (revDiff v i.rev) (b i.rev)=((spins v b).2 i:ℤ)-((spins v b).1 i:ℤ) := by
  cases e:b i.rev <;> simp [signStep,revDiff,spins,e]

theorem safe_is_conjugate {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool) (h:safe (revDiff v) 0 b):
    gapTests (fun _=>0) ⟨d,spins v b⟩ := by
  intro k hk
  let w(i:Fin d):ℤ:=((min k (i.rev.val+1):ℕ):ℤ)
  have ant:Antitone w:=by
    intro i j hij
    change ((min k (j.rev.val+1):ℕ):ℤ)≤((min k (i.rev.val+1):ℕ):ℤ)
    exact_mod_cast min_le_min_left k (Nat.add_le_add_right ((Fin.rev_le_rev).mpr hij) 1)
  have P:=safe_weighted (revDiff v) 0 b h w k (by positivity)
    (fun i=>by dsimp [w];positivity) ant (fun i=>by dsimp [w];exact_mod_cast min_le_left k _)
  rw [zero_mul,zero_add,←Equiv.sum_comp (@Fin.revPerm d) (fun i=>w i*signStep (revDiff v i) (b i))] at P
  simp only [Fin.revPerm_apply,spins_signed,w,Fin.rev_rev,mul_sub,sum_sub_distrib] at P
  change cappedMass k (spins v b).1+0≤cappedMass k (spins v b).2
  rw [Nat.add_zero]
  unfold cappedMass
  exact_mod_cast sub_nonneg.mp P

theorem observableBudget {d:ℕ} (v:ArrayPair d):
    budget (revDiff v)≤(sizeOfArrays d v:ℤ) := by
  unfold budget
  rw [←Equiv.sum_comp (@Fin.revPerm d) (fun i=>|revDiff v i|)]
  simp only [Fin.revPerm_apply,revDiff,Fin.rev_rev]
  have F:(∑i:Fin d, |(v.2 i:ℤ)-(v.1 i:ℤ)|)≤∑i:Fin d,
      (((i.val+1:ℕ):ℤ)*(v.1 i:ℤ)+((i.val+1:ℕ):ℤ)*(v.2 i:ℤ)) := by
    apply sum_le_sum;intro i _
    apply abs_le.mpr
    constructor <;> push_cast <;> nlinarith only [Int.natCast_nonneg (v.1 i),Int.natCast_nonneg (v.2 i),
      mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg (v.1 i)),
      mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg (v.2 i))]
  simp only [sum_add_distrib] at F
  unfold sizeOfArrays arrayMass
  push_cast at *
  linarith only [F,sq_nonneg (d:ℤ)]

open Classical in
/-- On *every individual sign orbit*, a polynomial fraction of the
sign assignments pass all genuine Durfee conjugate-dominance cuts. -/
theorem orbit_conjugate_count {d:ℕ} (v:ArrayPair d):
    (2:ℤ)^d ≤
      ((∑b:Fin d→Bool,if gapTests (fun _=>0) ⟨d,spins v b⟩ then (1:ℕ) else 0):ℤ)*
      (1+(sizeOfArrays d v:ℤ)) := by
  classical
  have P:=signed_ballot_bound (revDiff v)
  have Q:paths (revDiff v) 0 ≤ ∑b:Fin d→Bool,if gapTests (fun _=>0) ⟨d,spins v b⟩ then (1:ℕ) else 0 := by
    apply sum_le_sum;intro b _
    by_cases h:safe (revDiff v) 0 b
    · simp [h,safe_is_conjugate v b h]
    · simp [h]
  exact P.trans (mul_le_mul (by exact_mod_cast Q) (by linarith only [observableBudget v])
    (by dsimp [budget];positivity) (by positivity))

#print axioms safe_is_conjugate
#print axioms orbit_conjugate_count
end KiwiLean.R007.Switch

