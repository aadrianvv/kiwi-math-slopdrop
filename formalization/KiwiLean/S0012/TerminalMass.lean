import KiwiLean.S0012.CensoredWeights
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Every nonempty eligible search expends exactly one unit of terminal
selection mass. Shortest-route ties are resolved by genuinely normalized
uniform choices and cannot introduce an infinite delay. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

def consPartition : Unit ⊕ (ℕ×Address) ≃ Address where
  toFun := Sum.elim (fun _=>[]) (fun p=>p.1::p.2)
  invFun | [] => Sum.inl () | i::w => Sum.inr (i,w)
  left_inv := by rintro (⟨⟩|⟨i,w⟩) <;> rfl
  right_inv := by intro w;cases w <;> rfl

theorem tsum_address_by_head (f : Address→ℝ≥0∞) :
    ∑' w : Address,f w = f [] + ∑' i : ℕ, ∑' w : Address,f (i::w) := by
  rw [←consPartition.tsum_eq f,ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit,f [])+(∑' p : ℕ×Address,f (p.1::p.2))=_
  have h0 : (∑' _ : Unit,f [])=f [] := by simp [tsum_fintype]
  rw [h0]
  exact congrArg (fun z : ℝ≥0∞=>f []+z) (ENNReal.tsum_prod (f:=fun (i : ℕ) (w : Address)=>f (i::w)))

namespace Schedule
variable (s : Schedule)

theorem terminalWeight_mass (n : ℕ) {T : Tree} (h : s.eligible (fun U=>s.CensoredOK U n) n T) :
    (∑' w : Address,s.terminalWeight n w T)=1 := by
  let d := s.routeDistance (fun U=>s.CensoredOK U n) n
  suffices H : ∀ l : ℕ,∀ U : Tree,d U=l → s.eligible (fun Y=>s.CensoredOK Y n) n U →
      (∑' w : Address,s.terminalWeight n w U)=1 by exact H _ T rfl h
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro U hd he
    by_cases hroot : U []=s.marker n
    · rw [tsum_eq_single ([]:Address)]
      · simp [terminalWeight,hroot]
      · intro w hn; cases w with
        | nil => exact False.elim (hn rfl)
        | cons i w => simp [terminalWeight,hroot]
    · obtain ⟨i,hi,hshort⟩:=s.eligible_shortPlan_exists (fun Y=>s.CensoredOK Y n) n he hroot
      let S:=s.shortSet n U
      have hS : S.Nonempty := ⟨i,(s.mem_shortSet n U i).mpr ⟨hi,hshort⟩⟩
      have hchild (j : ℕ) (hj : j∈S) :
          (∑' w : Address,s.terminalWeight n w (below U [j]))=1 := by
        obtain ⟨hc,hs⟩:=s.shortPlan_decreases (fun Y=>s.CensoredOK Y n) n ((s.mem_shortSet n U j).mp hj).2
        have hdist : d (below U [j])+1=l := hs.trans hd
        exact ih _ (by omega) _ rfl hc
      rw [tsum_address_by_head]
      simp only [terminalWeight,hroot,ite_false,zero_add]
      simp_rw [ENNReal.tsum_mul_left]
      rw [tsum_eq_sum (s:=S)]
      · calc
          _ = ∑ j∈S,ENNReal.ofReal (unifSplit S j) := by
            apply Finset.sum_congr rfl;intro j hj
            rw [hchild j hj,mul_one]
          _ = 1 := by
            rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>unifSplit_nonneg S j),sum_unifSplit S S (by rfl) hS,ENNReal.ofReal_one]
      · intro j hj; change ENNReal.ofReal (unifSplit S j)*_=0; simp [unifSplit,hj]

theorem terminalWeight_offsearch (n : ℕ) {T : Tree}
    (h : ¬s.eligible (fun U=>s.CensoredOK U n) n T) (v : Address) : s.terminalWeight n v T=0 := by
  have hd : T []≠s.marker n := fun he => h ⟨[],Nat.zero_le _,he⟩
  cases v with
  | nil => simp [terminalWeight,hd]
  | cons i w =>
    have hi : i∉s.shortSet n T := by
      intro hi
      obtain ⟨u,hl,hr,_⟩:=((s.mem_shortSet n T i).mp hi).2
      exact h ⟨i::u,hl,hr⟩
    simp [terminalWeight,hd,unifSplit,hi]

theorem total_terminalWeight (n : ℕ) (T : Tree) :
    (∑' v : Address,s.terminalWeight n v T)=if s.eligible (fun U=>s.CensoredOK U n) n T then 1 else 0 := by
  by_cases h : s.eligible (fun U=>s.CensoredOK U n) n T
  · rw [ite_eq_left h,s.terminalWeight_mass n h]
  · simp [h,s.terminalWeight_offsearch n h]

#print axioms terminalWeight_mass
end Schedule
end
end KiwiLean.S0012
