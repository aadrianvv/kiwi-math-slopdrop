import KiwiLean.S0047.CriticalHookRestrictedTrace

/-! From the *ordinary* two-block restriction rule, the signed Pieri branching
at the conjugate hooks, and the ordinary critical-hook floor to the literal two
nonzero exchange eigenspaces. The signed trace estimate is a conclusion, not an
input. The two classical branching identifications still require proofs. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

/-- The conjugate of `(N-r,1^r)` without relying on equality of diagrams
having the same printed name. -/
def conjugateHook (N r : ℕ) (h : r<N) : Nat.Partition N where
  parts := (r+1) ::ₘ Multiset.replicate (N-r-1) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with e|e
    · omega
    · have := Multiset.eq_of_mem_replicate e
      omega
  parts_sum := by simp;omega

def hookRank (m r : ℕ) (b : Bool) : ℕ := if h:r<(staircase m).card then
  signedMultiplicity (stairTableau m) (partitionTableau (conjugateHook _ r h)) b else 0

def hookDifference (m r : ℕ) : ℂ := (hookRank m r true:ℂ)-(hookRank m r false:ℂ)

lemma level_bound {m r : ℕ} (hm : 1≤m) (hr : r<m) : r<(staircase m).card := by
  have K := staircase_card_double m
  have := Nat.mul_le_mul_right m (show 2≤m+1 by omega)
  nlinarith

/-- Pieri for each individual true flip subrepresentation, with its precise
left sign / right trivial subgroup and exact conjugate hook targets. -/
def HookPieri (m : ℕ) (hm : 1≤m) : Prop := ∀r (hr:r<m) (p : Bool),
  restrictedRank m r (level_bound hm hr).le p =
    hookRank m r p+(if r=0 then 0 else hookRank m (r-1) p)

lemma difference_adjacent {m r : ℕ} {hm : 1≤m} (hr : r<m) (pieri : HookPieri m hm) :
  (restrictedRank m r (level_bound hm hr).le true:ℂ)-(restrictedRank m r (level_bound hm hr).le false:ℂ)=
  hookDifference m r + (if r=0 then 0 else hookDifference m (r-1)) := by
  rw [pieri r hr true,pieri r hr false];unfold hookDifference
  split <;> push_cast <;> ring

lemma alternate_telescope {k : ℕ} (x : ℕ→ℂ) (w : ℕ→ℝ)
    (H : ∀j,j<k→‖x j+(if j=0 then 0 else x (j-1))‖≤w j) :
    ∀j,j<k→‖x j‖≤∑i∈Finset.range (j+1), w i := by
  intro j
  induction j with
  | zero=>intro hk;simpa using H 0 hk
  | succ j ih=>
    intro hk
    have B : ‖x (j+1)+x j‖≤w (j+1) := by simpa using H (j+1) hk
    calc
      _ = ‖(x (j+1)+x j)-x j‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x (j+1)+x j‖+‖x j‖ := norm_sub_le _ _
      _ ≤ w (j+1)+∑i∈Finset.range (j+1),w i := add_le_add B (ih (by omega))
      _ = _ := by
        rw [Finset.sum_range_succ (n:=j+1) (f:=w),add_comm]

lemma nat_distance_norm (s a : ℕ) : (((s-a)+(a-s):ℕ):ℝ)= ‖(s:ℂ)-(a:ℂ)‖ := by
  rcases le_total s a with h|h
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
    simp
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
    simp

theorem true_hook_diff_from_branching {m : ℕ} (hm : 1≤m)
    (decomp : ∀r (hr:r<m),SkewBranchExpansion m r (level_bound hm hr).le)
    (pieri : HookPieri m hm) :
    (hookRank m (m-1) true-hookRank m (m-1) false)+
      (hookRank m (m-1) false-hookRank m (m-1) true)≤trueBudget m := by
  have bound := alternate_telescope (k:=m) (hookDifference m) (fun r=>(trueLayer m r:ℝ))
    (fun r hr=> (difference_adjacent hr pieri) ▸ restricted_diff_bound (level_bound hm hr).le (decomp r hr)) (m-1) (by omega)
  have sub : m-1+1=m := by omega
  rw [sub,←Fin.sum_univ_eq_sum_range] at bound
  have res : ‖hookDifference m (m-1)‖ ≤ (trueBudget m:ℝ) := by simpa [trueBudget] using bound
  unfold hookDifference at res
  rw [←nat_distance_norm] at res
  exact_mod_cast res

theorem genuine_critical_from_branching {m : ℕ} (hm : 8≤m)
    (decomp : ∀r (hr:r<m),SkewBranchExpansion m r (level_bound (by omega) hr).le)
    (pieri : HookPieri m (by omega))
    (floor : m.factorial≤2*(hookRank m (m-1) true+hookRank m (m-1) false)) :
    0<hookRank m (m-1) true ∧ 0<hookRank m (m-1) false :=
  critical_from_skew_restriction hm floor (true_hook_diff_from_branching (by omega) decomp pieri)

#print axioms true_hook_diff_from_branching
#print axioms genuine_critical_from_branching
end
end KiwiLean.S0047.CriticalHook
