import KiwiLean.S0047.FiniteCornerFloor

/-! The two sign-isotypic ranks on a point stabilizer are bounded
above by the number of rows of the source. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section
open scoped Classical

theorem predecessor_bound {n : ℕ} {α : YoungDiagram} (size : α.card = n+1) :
    (univ.filter (fun b : Nat.Partition n => partitionDiagram b ≤ α)).card ≤ α.colLen 0 := by
  let S := univ.filter (fun b : Nat.Partition n => partitionDiagram b ≤ α)
  have pick (b : Nat.Partition n) (hb : b ∈ S) :
      ∃ i < α.colLen 0, (partitionDiagram b).cells = α.cells.erase (i,α.rowLen i-1) := by
    have B : (partitionDiagram b).card = n := card_ofPartition b
    have le := (mem_filter.mp hb).2
    obtain ⟨⟨i,j⟩,off,E⟩ := YoungGraph.one_more le (show α.card = (partitionDiagram b).card+1 by omega)
    have hit : (i,j) ∈ α.cells := by rw [E];simp
    have step : ¬ j+1 < α.rowLen i := by
      intro h
      have H : (i,j+1) ∈ α.cells := mem_iff_lt_rowLen.mpr h
      rw [E,mem_insert] at H
      have J : (i,j+1) ∈ partitionDiagram b := H.resolve_left (by simp)
      exact off (mem_iff_lt_rowLen.mpr (by have := mem_iff_lt_rowLen.mp J;omega))
    have top := mem_iff_lt_rowLen.mp (show (i,j) ∈ α from hit)
    have low := mem_iff_lt_colLen.mp (show (i,0) ∈ α from mem_iff_lt_rowLen.mpr (by omega))
    refine ⟨i,low,?_⟩
    rw [show α.rowLen i-1 = j by omega,E,erase_insert off]
  choose! f bound E using pick
  have H : S.card ≤ (range (α.colLen 0)).card := by
    apply card_le_card_of_injOn f
    · exact fun b h => mem_range.mpr (bound b h)
    intro b hb c hc eq
    apply partitionDiagram_injective
    apply YoungGraph.diagram_ext_cells
    rw [E b hb,E c hc,eq]
  rwa [card_range] at H

lemma contribution_le {n : ℕ} (p : Bool) (b : Nat.Partition n) :
    (contribution p b).re ≤ 2 := by
  let z := indicator (partitionTableau b) true
  have H : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (indicator_norm_le _ _)
  have := abs_le.mp H
  change ((1:ℂ)+flipSign ℂ p*z).re ≤ 2
  cases p <;> simp [flipSign] <;> linarith

theorem point_upper {n : ℕ} {α : YoungDiagram}
    (a : Tableau (n+1) α) (ha : α.transpose=α) (hn : 1 < n+1) (p : Bool) :
    signedMultiplicity a (partitionTableau (conjugateHook _ 1 hn)) p +
      signedMultiplicity a (partitionTableau (conjugateHook _ 0 (by omega))) p ≤ α.colLen 0 := by
  let S := univ.filter (fun b : Nat.Partition n => partitionDiagram b ≤ α)
  have size : α.card = n+1 := by simpa using (Fintype.card_congr a).symm
  have point := point_sum a ha p
  rw [point_pieri a p hn,←sum_filter] at point
  have J : (∑ b ∈ S, contribution p b).re ≤ 2*(α.colLen 0:ℝ) := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ _b ∈ S, (2:ℝ) := sum_le_sum (fun b _ => contribution_le p b)
      _ = 2 * (S.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        have K : (S.card:ℝ) ≤ α.colLen 0 := by exact_mod_cast predecessor_bound size
        linarith
  unfold S at J
  rw [←point] at J
  norm_num [Complex.mul_re] at J
  exact_mod_cast J

#print axioms point_upper
end
end KiwiLean.S0047.CriticalHook
