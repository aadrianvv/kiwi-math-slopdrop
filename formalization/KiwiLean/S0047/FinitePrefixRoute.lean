import KiwiLean.S0047.FiniteDonorReach

/-! A donor route can be certified before the full list of rows is
known, as soon as the gaps at all required column heights are fixed. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape
set_option maxHeartbeats 1500000

def routeCheck (routes : List (List ℕ)) (k n : ℕ) (p : List ℕ) : Bool :=
  match routes[k]? with
  | none => false
  | some w =>
    decide ((n = 0 ∨ (3 ≤ p.length ∧ ∀ j ∈ w, j < p.length)) ∧ patternFits w p)

theorem route_sound {i : Fin 55} {routes : List (List ℕ)}
    (apply_route : ∀ w ∈ routes, ∀ {μ : YoungDiagram}, Tableau (i.val+10) μ →
      Removable (columnShape w) μ → Both (finiteSource i) μ)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ)
    {k n : ℕ} {p ys : List ℕ} (rows : μ.rowLens = p++ys) (size : ys.sum = n)
    (pass : routeCheck routes k n p = true) :
    Both (finiteSource i) μ := by
  unfold routeCheck at pass
  cases eq : routes[k]? with
  | none => simp [eq] at pass
  | some w =>
    simp only [eq,decide_eq_true_eq] at pass
    apply apply_route w (List.mem_of_getElem? eq) t
    obtain ⟨len,fit⟩ := pass
    rcases len with n0|⟨len,below⟩
    · have nil : ys = [] := by
        cases ys with
        | nil => rfl
        | cons a l =>
          have := μ.pos_of_mem_rowLens a (by simp [rows])
          rw [List.sum_cons] at size
          omega
      rw [nil,List.append_nil] at rows
      exact pattern_removable (by rwa [rows])
    have read (j : ℕ) (hj : j < p.length) : μ.rowLen j = readRow p j := by
      rw [←readRow_rowLens,rows,readRow,List.getElem?_append_left hj]
      rfl
    have low : (columnShape w).colLen 0 < p.length := by
      by_contra! h
      have j : p.length-1 < (columnShape w).colLen 0 := by omega
      have high := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr j)
      have count : w.countP (fun n => decide (p.length-1 < n)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro v hv
        have := below v hv
        simp only [decide_eq_true_eq]
        omega
      rw [columnShape_rowLen,count] at high
      omega
    unfold Removable GapFits
    simp only [columnShape_rowLen]
    refine ⟨?_,?_⟩
    · intro j hj
      rw [read j (by omega),read (j+1) (by omega)]
      have bound := BaseCert.height_le_area (columnShape w)
      rw [columnShape_card] at bound
      exact fit.1 j (List.mem_range.mpr (by omega))
    rw [read 0 (by omega),read 1 (by omega),read 2 (by omega)]
    exact fit.2

#print axioms route_sound
end
end KiwiLean.S0047.FiniteCore.Prefix
