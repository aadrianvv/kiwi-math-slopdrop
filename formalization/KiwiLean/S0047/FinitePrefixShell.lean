import KiwiLean.S0047.SmallCharLift
import KiwiLean.S0047.RankedReduction

/-! A complete finite signed-square certificate may use a different class prefix for every
irreducible. Only the source character is read everywhere, once. For the target, the unread
squared norm comes from the actual Specht character orthogonality identity. -/
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl
noncomputable section

def quickClassCatalogue (n : ℕ) : Finset (Multiset ℕ) := ((quickPartitionRows n n).map rowCutType).toFinset

theorem quickClassCatalogue_eq (n : ℕ) : quickClassCatalogue n = reducedCycleTypes n := by
  simpa only [quickClassCatalogue,quickPartitionRows_eq,rowClassCatalogue] using rowClassCatalogue_eq n

def rowNeedsBoth (v : List ℕ) : Bool :=
  decide (v.length ≠ 1 ∧ readRow v 0 ≠ 1 ∧ ¬(v.length=2 ∧ readRow v 1≤2))

def prefixAt (order : List (Multiset ℕ)) (k : ℕ) : Finset (Multiset ℕ) := (order.take k).toFinset

def prefixGood (n : ℕ) (X Y : Multiset ℕ → ℤ) (U : Bool → ℤ)
    (cut : Finset (Multiset ℕ)) (p : Bool) : Bool :=
  let H := twiceSignedRow p X
  let r := correlation cut (classSize n) H Y
  decide (0 < r ∧ (U p - energy cut (classSize n) H) * (n.factorial - energy cut (classSize n) Y) < r^2)

def prefixPairCheck (n : ℕ) (F : RowEvaluator) (X : Multiset ℕ → ℤ) (U : Bool → ℤ)
    (order : List (Multiset ℕ)) (limit : List ℕ → ℕ) (v : List ℕ) : Bool :=
  let Y := fun u => F v (quickFullRows n u)
  let cut := prefixAt order (limit v)
  !rowNeedsBoth v || (prefixGood n X Y U cut true && prefixGood n X Y U cut false)

theorem complete_row_prefix_certificate {n N : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (hn : 10≤n) (ha : α.transpose=α) (hN : n≤N) (F : RowEvaluator) (hF : RowEvaluatorCorrect N F)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ)) (limit : List ℕ → ℕ)
    (hX : ∀ u ∈ quickClassCatalogue n, X u = F α.rowLens (quickFullRows n u))
    (hU : ∀ p, energy (quickClassCatalogue n) (classSize n) (twiceSignedRow p X) = U p)
    (ho : ∀ u ∈ order, u ∈ quickClassCatalogue n)
    (hk : (quickPartitionRows n n).all (prefixPairCheck n F X U order limit) = true) :
    OptimalSplitSource a := by
  apply (optimal_iff_double_required hn a ha).mpr
  intro μ t hreq
  have hμ : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have hr := List.all_eq_true.mp hk μ.rowLens (by rw [quickPartitionRows_eq,←hμ];exact rowLens_in_partitionRows μ)
  have hb : rowNeedsBoth μ.rowLens = true := by simpa only [rowNeedsBoth,length_rowLens,
    readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hreq
  simp only [prefixPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  let Y := fun u => F μ.rowLens (quickFullRows n u)
  let cut := prefixAt order (limit μ.rowLens)
  have hh (p : Bool) (hc : prefixGood n X Y U cut p = true) : 0 < signedMultiplicity a t p := by
    have H := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ H.1
    · simpa only [←quickClassCatalogue_eq,hU] using H.2
    · intro g
      rw [hX _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
      exact hF.genuine hN a g
    · intro g
      simpa only [Y,quickFullRows_eq,fullCycleRows_perm] using hF.genuine hN t g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact ho u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨hh true hr.1,hh false hr.2⟩

#print axioms complete_row_prefix_certificate
end
end KiwiLean.S0047
