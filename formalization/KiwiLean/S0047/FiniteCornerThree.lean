import KiwiLean.S0047.CriticalHookLRStep
import KiwiLean.S0047.FiniteSources

/-! Detect three different off-diagonal removable corners from
the literal row lists. Each removal gives a distinct asymmetric
predecessor of the self-conjugate diagram. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungGraph YoungDiagram
noncomputable section

def GoodCorner (α : YoungDiagram) (i : ℕ) : Prop :=
  α.rowLen (i+1) < α.rowLen i ∧ i+1 ≠ α.rowLen i

def cornerOf {α : YoungDiagram} {i : ℕ} (h : GoodCorner α i) : YoungGraph.Removable α := by
  obtain ⟨step,_⟩ := h
  refine ⟨(i,α.rowLen i-1),mem_iff_lt_rowLen.mpr (by omega),?_⟩
  rintro ⟨a,b⟩ hab ⟨left,right⟩
  change i ≤ a at left
  change α.rowLen i-1 ≤ b at right
  have B := mem_iff_lt_rowLen.mp hab
  by_cases eq : a = i
  · subst a
    simp only [Prod.mk.injEq]
    exact ⟨trivial,le_antisymm (by omega) right⟩
  have := α.rowLen_anti (i+1) a (by omega)
  omega

theorem corner_asymmetric {α : YoungDiagram} (ha : α.transpose = α) {i : ℕ}
    (h : GoodCorner α i) : (removed (cornerOf h)).transpose ≠ removed (cornerOf h) := by
  let c := cornerOf h
  have ne : c.val.swap ≠ c.val := by
    change (α.rowLen i-1,i) ≠ (i,α.rowLen i-1)
    obtain ⟨step,off⟩ := h
    simp only [ne_eq,Prod.mk.injEq]
    omega
  have inside : c.val.swap ∈ α := by
    have both : c.val.swap ∈ α.transpose := mem_transpose.mpr (by rw [Prod.swap_swap]; exact c.property.1)
    rwa [ha] at both
  have moved : c.val ∈ (removed c).transpose :=
    mem_transpose.mpr (mem_erase.mpr ⟨ne,inside⟩)
  intro E
  change (removed c).transpose = removed c at E
  rw [E] at moved
  exact (mem_erase.mp moved).1 rfl

theorem three_predecessors {n : ℕ} {α : YoungDiagram} (size : α.card = n+1)
    (ha : α.transpose = α) {i j k : ℕ} (ij : i < j) (jk : j < k)
    (I : GoodCorner α i) (J : GoodCorner α j) (K : GoodCorner α k) :
    ∃ S : Finset (Nat.Partition n), 3 ≤ S.card ∧
      ∀ b ∈ S, partitionDiagram b ≤ α ∧ (partitionDiagram b).transpose ≠ partitionDiagram b := by
  classical
  have sz (c : YoungGraph.Removable α) : (removed c).card = n := by
    have H : (removed c).card+1 = α.card := Finset.card_erase_add_one c.property.1
    omega
  let f (c : YoungGraph.Removable α) := (removed c).toPartition (sz c)
  have E (c : YoungGraph.Removable α) : partitionDiagram (f c) = removed c :=
    ofPartition_toPartition (sz c)
  have inj : Function.Injective f := by
    intro x y he
    apply (removedEquiv α).injective
    apply Subtype.ext
    change removed x = removed y
    rw [←E,←E,he]
  have sep {a b : ℕ} (h : a < b) (A : GoodCorner α a) (B : GoodCorner α b) :
      f (cornerOf A) ≠ f (cornerOf B) := by
    intro same
    have := congrArg (fun c : YoungGraph.Removable α => c.val.1) (inj same)
    exact h.ne this
  refine ⟨{f (cornerOf I),f (cornerOf J),f (cornerOf K)},?_,?_⟩
  · rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · simp [sep jk J K]
    simp [sep ij I J,sep (ij.trans jk) I K]
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl <;> rw [E] <;>
    exact ⟨fun _ h => mem_of_mem_erase h,corner_asymmetric ha _⟩

theorem three_of_top_rows {n : ℕ} {α : YoungDiagram} (size : α.card = n+1)
    (ha : α.transpose = α) (step : α.rowLen 1 < α.rowLen 0)
    (next : α.rowLen 2 < α.rowLen 1) (wide : 3 ≤ α.rowLen 1) :
    ∃ S : Finset (Nat.Partition n), 3 ≤ S.card ∧
      ∀ b ∈ S, partitionDiagram b ≤ α ∧ (partitionDiagram b).transpose ≠ partitionDiagram b := by
  let k := α.rowLen 0 - 1
  have E : k+1 = α.colLen 0 := by
    have H := colLen_transpose α 0
    rw [ha] at H
    unfold k
    omega
  have L : α.rowLen k = 1 := by
    have P := mem_iff_lt_rowLen.mp (show (k,0) ∈ α from mem_iff_lt_colLen.mpr (by omega))
    have Z : ¬ 1 < α.rowLen k := by
      intro h
      have K : (1,k) ∈ α.transpose := mem_transpose.mpr (mem_iff_lt_rowLen.mpr h)
      rw [ha,mem_iff_lt_rowLen] at K
      unfold k at K
      omega
    omega
  have Z : α.rowLen (k+1) = 0 := by
    by_contra! h
    have := mem_iff_lt_colLen.mp (show (k+1,0) ∈ α from mem_iff_lt_rowLen.mpr (by omega))
    omega
  apply three_predecessors size ha (i:=0) (j:=1) (k:=k) (by decide)
    (by unfold k;omega)
  · exact ⟨step,by omega⟩
  · exact ⟨next,by omega⟩
  exact ⟨by omega,by unfold k at *;omega⟩

set_option maxHeartbeats 0 in
theorem finite_predecessors {i : Fin 55} (h : 5 ≤ i.val) :
    ∃ S : Finset (Nat.Partition (i.val+9)), 3 ≤ S.card ∧
      ∀ b ∈ S, partitionDiagram b ≤ finiteSource i ∧
        (partitionDiagram b).transpose ≠ partitionDiagram b := by
  have table : ∀ j : Fin 55, 5 ≤ j.val →
      readRow (finiteSourceRows j) 1 < readRow (finiteSourceRows j) 0 ∧
      readRow (finiteSourceRows j) 2 < readRow (finiteSourceRows j) 1 ∧
      3 ≤ readRow (finiteSourceRows j) 1 := by decide +kernel
  have pos : ∀ j : Fin 55, ∀ x ∈ finiteSourceRows j, 0 < x := by decide
  have E : (finiteSource i).rowLens = finiteSourceRows i :=
    rowLens_ofRowLens_eq_self (pos i)
  have H := table i h
  rw [←E,readRow_rowLens,readRow_rowLens,readRow_rowLens] at H
  exact three_of_top_rows (finiteSource_card i) (finiteSource_self_conjugate i) H.1 H.2.1 H.2.2

#print axioms finite_predecessors
end
end KiwiLean.S0047.CriticalHook
