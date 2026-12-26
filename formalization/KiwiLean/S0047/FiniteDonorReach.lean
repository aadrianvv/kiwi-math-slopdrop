import KiwiLean.S0047.FiniteDonorChain

/-! Any certified list of column patterns can be excluded from a degree
using only the double occurrences from earlier degrees. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def Reach (i : Fin 55) (w : List ℕ) : Prop :=
  ∃ j : Fin 55, 5 ≤ j.val ∧ j.val < i.val ∧ Active j ∧ Route j (finiteSourceRows i) w

def HasRoute (i : Fin 55) (μ : YoungDiagram) : Prop :=
  ∃ w, Reach i w ∧ Removable (columnShape w) μ

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem Route.reach {i j : Fin 55} {w : List ℕ}
    (H : Route j (finiteSourceRows i) w)
    (bound : 5 ≤ j.val ∧ j.val < i.val ∧ Active j) : Reach i w :=
  ⟨j,bound.1,bound.2.1,bound.2.2,H⟩

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem routed_of_base {i : Fin 55} {k : ℕ}
    (prior : ∀ j : Fin 55, 5 ≤ j.val → j.val < i.val → j.val ≤ k → Active j → Solved j) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) {w : List ℕ} (H : Reach i w)
    (bound : i.val ≤ k+w.sum) (R : Removable (columnShape w) μ) : Both (finiteSource i) μ := by
  obtain ⟨j,low,earlier,active,sz,step⟩ := H
  obtain ⟨fit,width,tail⟩ := R
  rw [source_as_rows,finiteSource_card] at sz
  have small : j.val ≤ k := by rw [columnShape_card] at sz;omega
  obtain ⟨ν,E,_⟩ := gap_split fit
  have size : ν.card = j.val+10 := by
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [←E,hAdd_card] at Y
    omega
  have req : ExteriorRequired ν := by
    rw [←E,hAdd_row] at width
    simp only [←E,hAdd_row] at tail
    have height : 2 ≤ ν.colLen 0 := by
      by_contra! h
      have := rowLen_zero_of_height_le ν (by omega : ν.colLen 0 ≤ 1)
      have := ν.rowLen_anti 1 2 (by decide)
      omega
    unfold ExteriorRequired
    by_cases h : ν.colLen 0 = 2
    · have := rowLen_zero_of_height_le ν h.le
      omega
    omega
  let a := canonicalTableau _ (finiteSource_card j)
  let r := canonicalTableau ν size
  have P := (prior j low earlier small active a).double_required ν r req
  rw [←E,←source_as_rows]
  apply step
  intro q
  exact Occurs.from_one a r (by cases q <;> first | exact P.1 | exact P.2)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem routed_of_prior {i : Fin 55} (prior : Prior i) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (H : HasRoute i μ) : Both (finiteSource i) μ := by
  obtain ⟨w,A,B⟩ := H
  exact routed_of_base (k:=i.val) (fun j lo hi _ => prior j lo hi) t A (by omega) B

def patternFits (w v : List ℕ) : Prop :=
  (∀ i ∈ List.range w.sum, readRow v (i+1) + w.countP (fun n => decide (i < n)) ≤
    readRow v i + w.countP (fun n => decide (i+1 < n))) ∧
  w.countP (fun n => decide (0 < n)) + 2 ≤ readRow v 0 ∧
  (w.countP (fun n => decide (2 < n)) < readRow v 2 ∨
    w.countP (fun n => decide (1 < n)) + 3 ≤ readRow v 1)

instance (w v : List ℕ) : Decidable (patternFits w v) := by
  unfold patternFits
  infer_instance

theorem pattern_removable {w : List ℕ} {μ : YoungDiagram}
    (H : patternFits w μ.rowLens) : Removable (columnShape w) μ := by
  unfold patternFits at H
  simp only [readRow_rowLens] at H
  unfold Removable GapFits
  simp only [columnShape_rowLen]
  refine ⟨fun i hi => H.1 i (List.mem_range.mpr ?_),H.2⟩
  have L := BaseCert.height_le_area (columnShape w)
  rw [columnShape_card] at L
  exact hi.trans_le L

#print axioms routed_of_prior
#print axioms pattern_removable
end
end KiwiLean.S0047.FiniteCore
