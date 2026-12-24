import KiwiLean.P6b.PairSweep
import KiwiLean.P6b.DeleteFiber

/-! Counting the exceptional tied radii and the translated pair grids. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def pairGrid (G : SimpleGraph V) (K : ℕ) : Finset (V → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : V ↦ range (K+1))).filter (PairFeasible G K)

theorem mem_pairGrid {G : SimpleGraph V} {K : ℕ} {x : V → ℕ} :
    x ∈ pairGrid G K ↔ PairFeasible G K x := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,h⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (h.1 i))

omit [Fintype V] [DecidableEq V] in
theorem radius_tie {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K)
    (h : edgeRadius K a = edgeRadius K b) : a = b ∨ a+b = K := by
  unfold edgeRadius at h
  rcases le_total a (K-a) with ha'|ha' <;>
    rcases le_total b (K-b) with hb'|hb'
  · rw [min_eq_left ha',min_eq_left hb'] at h
    exact Or.inl h
  · rw [min_eq_left ha',min_eq_right hb'] at h
    omega
  · rw [min_eq_right ha',min_eq_left hb'] at h
    omega
  · rw [min_eq_right ha',min_eq_right hb'] at h
    omega

private theorem card_tie_case (G : SimpleGraph V) (K : ℕ)
    (i j : V) (hij : i ≠ j) (b : Bool) :
    ((pairGrid G K).filter (fun x ↦ if b then x i = x j else x i + x j = K)).card ≤
      (K+1)^(Fintype.card V-1) := by
  classical
  let T := (pairGrid G K).filter (fun x ↦ if b then x i = x j else x i + x j = K)
  let A := Fintype.piFinset (fun _ : Remaining i ↦ range (K+1))
  have hcard : Fintype.card (Remaining i) = Fintype.card V-1 := by
    unfold Remaining
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  have hA : A.card = (K+1)^(Fintype.card V-1) := by
    simp [A,Fintype.card_piFinset,hcard]
  rw [← hA]
  apply Finset.card_le_card_of_injOn (restrictLabel i)
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro w
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_pairGrid.mp (mem_filter.mp hx).1).1 _))
  · intro x hx y hy he
    have H := congrFun he (⟨j,hij.symm⟩ : Remaining i)
    change x j = y j at H
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    apply restrictLabel_injective i
    refine Prod.ext he ?_
    change x i = y i
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ <;> omega

theorem pairGrid_tied_bound (G : SimpleGraph V) (K : ℕ) :
    ((pairGrid G K).filter (fun x ↦ ∃ i j : V, i ≠ j ∧ edgeRadius K (x i) = edgeRadius K (x j))).card ≤
      2 * (Fintype.card V)^2 * (K+1)^(Fintype.card V-1) := by
  classical
  let J := (univ : Finset (V × V × Bool)).filter (fun e ↦ e.1 ≠ e.2.1)
  let F (e : V × V × Bool) := (pairGrid G K).filter (fun x ↦
    if e.2.2 then x e.1 = x e.2.1 else x e.1 + x e.2.1 = K)
  have hc : (pairGrid G K).filter
      (fun x ↦ ∃ i j : V, i ≠ j ∧ edgeRadius K (x i) = edgeRadius K (x j)) ⊆ J.biUnion F := by
    intro x hx
    obtain ⟨hm,i,j,hij,he⟩ := mem_filter.mp hx
    have hF := mem_pairGrid.mp hm
    rcases radius_tie (hF.1 i) (hF.1 j) he with h|h
    · exact mem_biUnion.mpr ⟨(i,j,true),mem_filter.mpr ⟨mem_univ _,hij⟩,
        mem_filter.mpr ⟨hm,by simpa using h⟩⟩
    · exact mem_biUnion.mpr ⟨(i,j,false),mem_filter.mpr ⟨mem_univ _,hij⟩,
        mem_filter.mpr ⟨hm,by simpa using h⟩⟩
  refine ((card_le_card hc).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _ ∈ J, (K+1)^(Fintype.card V-1) :=
      sum_le_sum (fun e he ↦ card_tie_case G K _ _ (mem_filter.mp he).2 _)
    _ = J.card * (K+1)^(Fintype.card V-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      have H := card_le_univ J
      simpa only [Fintype.card_prod,Fintype.card_bool,pow_two,mul_assoc,mul_left_comm,mul_comm] using H)

#print axioms pairGrid_tied_bound
end
end KiwiLean.P6b
