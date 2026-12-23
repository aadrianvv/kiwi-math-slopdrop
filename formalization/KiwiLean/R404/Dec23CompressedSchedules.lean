import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic
/-! An observable with at most m bad dyadic layers is covered by
testing whole uninterrupted runs. Only the gap indices are selected,
never any site position. The exterior changes from the first type of
arm to the stronger type after the first cut. -/
noncomputable section
namespace KiwiLean.R404.ArmScaleCost
open Set
open scoped Classical

def compressed {Ω:Type*}(E F:ℕ→ℕ→Set Ω):ℕ→ℕ→ℕ→Set Ω
  | 0,i,t=>E i t
  | m+1,i,t=>E i t ∪ ⋃j∈Finset.Ico i t,(E i j∩compressed F F m (j+1) t)

theorem compressed_of_evidence {Ω:Type*}(E F:ℕ→ℕ→Set Ω)(m:ℕ){i t:ℕ}{w:Ω}{B:Finset ℕ}
    (order:i≤t)(ran:B⊆Finset.Ico i t)(small:B.card≤m)
    (first:∀a b,i≤a→a≤b→b≤t→Disjoint (Finset.Ico a b) B→(¬ ∃ j ∈ B, j < a)→w∈E a b)
    (later:∀a b,i≤a→a≤b→b≤t→Disjoint (Finset.Ico a b) B→(∃j∈B,j<a)→w∈F a b):
    w∈compressed E F m i t:=by
  induction m generalizing E F B i with
  | zero=>
    have empty:B=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
    exact first i t le_rfl order le_rfl (by rw [empty];exact disjoint_bot_right) (by simp [empty])
  | succ m ih=>
    by_cases empty:B=∅
    · exact Or.inl (first i t le_rfl order le_rfl (by rw [empty];exact disjoint_bot_right) (by simp [empty]))
    have non:=Finset.nonempty_iff_ne_empty.mpr empty
    let j:=B.min' non
    have mem:j∈B:=B.min'_mem non
    obtain ⟨ji,jt⟩:=Finset.mem_Ico.mp (ran mem)
    have none : ¬ ∃ h ∈ B, h < i := by
      rintro ⟨h,hh,hi⟩
      exact hi.not_ge (Finset.mem_Ico.mp (ran hh)).1
    have clean:Disjoint (Finset.Ico i j) B:=by
      apply Finset.disjoint_left.mpr
      intro q hq bq
      exact (Finset.mem_Ico.mp hq).2.not_ge (B.min'_le q bq)
    refine Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨ji,jt⟩,first _ _ le_rfl ji jt.le clean none,?_⟩⟩)
    let C:=B.erase j
    have Csmall:C.card≤m:=by rw [Finset.card_erase_of_mem mem];omega
    have Csub:C⊆Finset.Ico (j+1) t:=by
      intro q hq
      have g:=Finset.mem_erase.mp hq
      have low:=B.min'_le q g.2
      exact Finset.mem_Ico.mpr ⟨by change j≤q at low;omega,(Finset.mem_Ico.mp (ran g.2)).2⟩
    have suffix(a b:ℕ)(aj:j+1≤a)(ab:a≤b)(bt:b≤t)(cl:Disjoint (Finset.Ico a b) C):w∈F a b:=by
      apply later a b (by omega) ab bt _ ⟨j,mem,by omega⟩
      apply Finset.disjoint_left.mpr
      intro v hv bV
      have av: a≤v:=(Finset.mem_Ico.mp hv).1
      exact Finset.disjoint_left.mp cl hv (Finset.mem_erase.mpr ⟨by omega,bV⟩)
    exact ih F F (by omega) Csub Csmall (fun a b ai ab bt cl _=>suffix a b ai ab bt cl) (fun a b ai ab bt cl _=>suffix a b ai ab bt cl)

#print axioms compressed_of_evidence
end KiwiLean.R404.ArmScaleCost