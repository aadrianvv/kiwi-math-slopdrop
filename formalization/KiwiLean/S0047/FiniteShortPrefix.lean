import KiwiLean.S0047.FinitePrefixShell
import KiwiLean.S0047.SignedShapeSemigroup

/-! Spectral certificates can evaluate tall targets on the shorter
transposed list. The permutation sign belongs inside every character
term, before summing the exchange correlations. -/
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl OAI.Saxl.Columns
noncomputable section

def turnedRows (v : List ℕ) :=
  (List.range (readRow v 0)).map fun i => v.countP (fun n => decide (i < n))

theorem turnedRows_eq (μ : YoungDiagram) : turnedRows μ.rowLens = μ.transpose.rowLens := by
  have E := Shape.original_columns μ.transpose
  rw [transpose_transpose] at E
  have R (i : ℕ) : μ.rowLens.countP (fun n => decide (i < n)) = μ.transpose.rowLen i := by
    rw [←columnShape_rowLen,E]
  unfold turnedRows
  rw [readRow_rowLens]
  simp only [R]
  unfold rowLens
  rw [colLen_transpose]

def shortTarget (n : ℕ) (F : RowEvaluator) (v : List ℕ) (u : Multiset ℕ) :=
  if readRow v 0 < v.length then
    (-1:ℤ)^(u.sum+u.card) * F (turnedRows v) (quickFullRows n u)
  else F v (quickFullRows n u)

theorem shortTarget_genuine {n N : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (hN : n ≤ N) (F : RowEvaluator) (hF : RowEvaluatorCorrect N F) (g : Equiv.Perm (Fin n)) :
    (shortTarget n F μ.rowLens g.cycleType : ℂ) = (spechtRep t).character g := by
  unfold shortTarget
  split
  · rw [turnedRows_eq,quickFullRows_eq,fullCycleRows_perm,Int.cast_mul,
      hF.genuine hN (transposeTableau t) g,char_specht_transpose t g,signC_def,
      Equiv.Perm.sign_of_cycleType]
    simp
  · rw [quickFullRows_eq,fullCycleRows_perm]
    exact hF.genuine hN t g

def shortPairCheck (n : ℕ) (F : RowEvaluator) (X : Multiset ℕ → ℤ) (U : Bool → ℤ)
    (order : List (Multiset ℕ)) (limit : List ℕ → ℕ) (v : List ℕ) : Bool :=
  let Y := shortTarget n F v
  let cut := prefixAt order (limit v)
  !rowNeedsBoth v || (prefixGood n X Y U cut true && prefixGood n X Y U cut false)

theorem short_row_prefix_certificate {n N : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (hn : 10≤n) (ha : α.transpose=α) (hN : n≤N) (F : RowEvaluator) (hF : RowEvaluatorCorrect N F)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ)) (limit : List ℕ → ℕ)
    (hX : ∀ u ∈ quickClassCatalogue n, X u = F α.rowLens (quickFullRows n u))
    (hU : ∀ p, energy (quickClassCatalogue n) (classSize n) (twiceSignedRow p X) = U p)
    (ho : ∀ u ∈ order, u ∈ quickClassCatalogue n)
    (hk : (quickPartitionRows n n).all (shortPairCheck n F X U order limit) = true) :
    OptimalSplitSource a := by
  apply (optimal_iff_double_required hn a ha).mpr
  intro μ t hreq
  have hμ : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have hr := List.all_eq_true.mp hk μ.rowLens (by rw [quickPartitionRows_eq,←hμ];exact rowLens_in_partitionRows μ)
  have hb : rowNeedsBoth μ.rowLens = true := by simpa only [rowNeedsBoth,length_rowLens,
    readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hreq
  simp only [shortPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  let Y := shortTarget n F μ.rowLens
  let cut := prefixAt order (limit μ.rowLens)
  have hh (p : Bool) (hc : prefixGood n X Y U cut p = true) : 0 < signedMultiplicity a t p := by
    have H := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ H.1
    · simpa only [←quickClassCatalogue_eq,hU] using H.2
    · intro g
      rw [hX _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
      exact hF.genuine hN a g
    · intro g
      exact shortTarget_genuine t hN F hF g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact ho u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨hh true hr.1,hh false hr.2⟩

#print axioms short_row_prefix_certificate
end
end KiwiLean.S0047
