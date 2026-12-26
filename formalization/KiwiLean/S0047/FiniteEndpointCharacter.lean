import KiwiLean.S0047.FiniteRimEndpoint
import KiwiLean.S0047.SmallHookLift

/-! A Murnaghan–Nakayama evaluator that reads the exact sign from
the two endpoints. It never tests the new diagram a second time. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

def endPairs (u : List ℕ) (k : ℕ) :=
  ((range u.length) ×ˢ (range u.length)).filter fun z => rimEndpoint u k z.1 z.2

private theorem endpoint_rows {μ : YoungDiagram} {k : ℕ} {z : ℕ × ℕ}
    (h : z ∈ endPairs μ.rowLens k) :
    ∃ ν : YoungDiagram, stripRowsAt μ.rowLens k z.1 z.2 = ν.rowLens ∧ μ.IsRimHook ν ∧
      μ.rimHookRows ν = Icc z.1 z.2 ∧ μ.card = ν.card+k :=
  rim_of_endpoint μ (mem_range.mp (mem_product.mp (mem_filter.mp h).1).2) (mem_filter.mp h).2

private theorem endpoint_inj (μ : YoungDiagram) (k : ℕ) :
    Set.InjOn (fun z => stripRowsAt μ.rowLens k z.1 z.2) (endPairs μ.rowLens k : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
  obtain ⟨ν,E,_,R,_⟩ := endpoint_rows h
  obtain ⟨ν',E',_,R',_⟩ := endpoint_rows h'
  have I : Icc a b = Icc c d := by
    rw [←R,←R',←changedRows_rowLens,←changedRows_rowLens,←E,←E']
    exact congrArg (changedRows μ.rowLens) eq
  have P : rimEndpoint μ.rowLens k a b := (mem_filter.mp h).2
  have Q : rimEndpoint μ.rowLens k c d := (mem_filter.mp h').2
  have L : c ≤ a := (mem_Icc.mp (I ▸ mem_Icc.mpr ⟨le_rfl,P.1⟩ : a ∈ Icc c d)).1
  have U : a ≤ c := (mem_Icc.mp (I.symm ▸ mem_Icc.mpr ⟨le_rfl,Q.1⟩ : c ∈ Icc a b)).1
  obtain rfl := le_antisymm U L
  exact Prod.ext rfl (rimEndpoint_unique μ P Q)

theorem sparse_endpoints {μ : YoungDiagram} {k : ℕ} (s : List ℕ)
    (size : μ.card = k+s.sum) (F : RowEvaluator) :
    (∑ v ∈ sparseLower μ.rowLens s.sum, rowRimWeight μ.rowLens v * F v s) =
      ∑ z ∈ endPairs μ.rowLens k, (-1:ℤ)^(z.2-z.1) * F (stripRowsAt μ.rowLens k z.1 z.2) s := by
  have exactR : sparseLower μ.rowLens s.sum = potentialRims μ.rowLens k := by
    unfold sparseLower
    rw [sum_rowLens_eq_card,size,Nat.add_sub_cancel]
    apply filter_eq_self.mpr
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨ν,E,H,_,N⟩ := endpoint_rows hz
    rw [E]
    refine ⟨?_,(rowRimTest_rowLens μ ν).mpr H⟩
    rw [show s.sum = ν.card by omega]
    exact (mem_partitionRows _ _ _).mp (rowLens_in_partitionRows ν)
  rw [exactR,show potentialRims μ.rowLens k = (endPairs μ.rowLens k).image
    (fun z => stripRowsAt μ.rowLens k z.1 z.2) by rfl,sum_image (endpoint_inj μ k)]
  apply sum_congr rfl
  intro z hz
  obtain ⟨ν,E,H,R,_⟩ := endpoint_rows hz
  rw [E,rowRimWeight_rowLens,ite_eq_left H,rimHookHeight_eq_sub R]

def endpointLift (N : ℕ) (F : RowEvaluator) (u c : List ℕ) : ℤ :=
  if c.sum ≤ N then F u c else match c with
    | [] => if u=[] then 1 else 0
    | k::s => ∑ z ∈ endPairs u k, (-1:ℤ)^(z.2-z.1) * F (stripRowsAt u k z.1 z.2) s

theorem endpointLift_correct {N : ℕ} {F : RowEvaluator} (hF : RowEvaluatorCorrect N F) :
    RowEvaluatorCorrect (N+1) (endpointLift N F) := by
  intro c u hn hc hu
  apply Eq.trans _ (liftChar_correct hF _ _ hn hc hu)
  have V := (mem_partitionRows _ _ _).mp hu
  let μ := ofRowLens u V.2.1
  have E : μ.rowLens = u := rowLens_ofRowLens_eq_self (fun x hx => (V.2.2 _ hx).1)
  have size : μ.card = c.sum := by rw [←sum_rowLens_eq_card,E,V.1]
  rw [←E,endpointLift.eq_def,liftChar.eq_def]
  split
  · rfl
  cases c with
  | nil => rfl
  | cons k s => exact (sparse_endpoints (k:=k) s (by simpa only [List.sum_cons] using size) F).symm

def endpointChar : ℕ → RowEvaluator
  | 0 => tenChar
  | j+1 => withHookTerminal (endpointLift (10+j) (endpointChar j))

theorem endpointChar_correct (j : ℕ) : RowEvaluatorCorrect (10+j) (endpointChar j) := by
  induction j with
  | zero => exact smallChar_correct 0
  | succ j ih => exact withHookTerminal_correct (endpointLift_correct ih)

#print axioms endpointChar_correct
end KiwiLean.S0047
