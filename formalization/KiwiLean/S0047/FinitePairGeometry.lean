import KiwiLean.S0047.FinitePairFloor
import KiwiLean.S0047.FiniteSources

/-! Removing two independent corners gives horizontal strips before
and after transposition. We exclude precisely the pairs whose removed
cells are fixed as a set by coordinate swap. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section

def RowPair (v : List ℕ) (i j : ℕ) : Prop :=
  i < j ∧ readRow v (i+1) < readRow v i ∧ readRow v (j+1) < readRow v j ∧
  ((readRow v i-1 ≠ i ∧ readRow v i-1 ≠ j) ∨ (readRow v j-1 ≠ i ∧ readRow v j-1 ≠ j))

instance (v : List ℕ) (i j : ℕ) : Decidable (RowPair v i j) := by
  unfold RowPair
  infer_instance

def rowPairs (v : List ℕ) : Finset (ℕ × ℕ) :=
  ((range v.length) ×ˢ (range v.length)).filter (fun z => RowPair v z.1 z.2)

private lemma corner_max {α : YoungDiagram} {i : ℕ} (h : α.rowLen (i+1)<α.rowLen i)
    {z : ℕ × ℕ} (hz : z ∈ α) (le : (i,α.rowLen i-1) ≤ z) : z = (i,α.rowLen i-1) := by
  obtain ⟨a,b⟩ := z
  have I : i ≤ a := le.1
  have J : α.rowLen i-1 ≤ b := le.2
  have B := mem_iff_lt_rowLen.mp hz
  by_cases e : a = i
  · subst a
    exact Prod.ext rfl (le_antisymm (by omega) J)
  have := α.rowLen_anti (i+1) a (by omega)
  omega

theorem pair_delete {n : ℕ} {α : YoungDiagram} (size : α.card = n+2)
    (ha : α.transpose = α) {i j : ℕ} (h : RowPair α.rowLens i j) :
    ∃ b : Nat.Partition n, GoodPair α b ∧
      ∀ k, ((k,α.rowLen k-1) ∈ α ∧ (k,α.rowLen k-1) ∉ partitionDiagram b) ↔ k=i ∨ k=j := by
  simp only [RowPair,readRow_rowLens] at h
  obtain ⟨ij,I,J,off⟩ := h
  let x := (i,α.rowLen i-1)
  let y := (j,α.rowLen j-1)
  have X : x ∈ α := mem_iff_lt_rowLen.mpr (by omega)
  have Y : y ∈ α := mem_iff_lt_rowLen.mpr (by omega)
  have diff : x.2 ≠ y.2 := by
    have := α.rowLen_anti (i+1) j ij
    unfold x y
    simp only
    omega
  let β : YoungDiagram := {
    cells := (α.cells.erase x).erase y
    isLowerSet := by
      intro a b le hb
      obtain ⟨ny,rest⟩ := mem_erase.mp hb
      obtain ⟨nx,hit⟩ := mem_erase.mp rest
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,α.isLowerSet le hit⟩⟩
      · intro same
        subst b
        exact ny (corner_max J hit le)
      · intro same
        subst b
        exact nx (corner_max I hit le) }
  have sz : β.card = n := by
    have H := card_erase_add_one (s:=α.cells) (a:=x) X
    have V : y ∈ α.cells.erase x := mem_erase.mpr ⟨fun e => ij.ne (congrArg Prod.fst e.symm),Y⟩
    have W := card_erase_add_one V
    change α.cells.card = n+2 at size
    change ((α.cells.erase x).erase y).card = n
    omega
  have M (z : ℕ × ℕ) : z ∈ β ↔ z ≠ y ∧ z ≠ x ∧ z ∈ α := by
    change z ∈ (α.cells.erase x).erase y ↔ _
    rw [Finset.mem_erase,Finset.mem_erase]
    rfl
  have lost (z : ℕ × ℕ) (hit : z ∈ α) (miss : z ∉ β) : z = x ∨ z = y := by
    rw [M] at miss
    tauto
  have H : HorizontalStrip β α := by
    refine ⟨fun z hz => ((M z).mp hz).2.2,?_⟩
    intro u hu nu v hv nv eq
    rcases lost u hu nu with rfl|rfl <;> rcases lost v hv nv with rfl|rfl <;>
      first | rfl | exact False.elim (diff eq) | exact False.elim (diff eq.symm)
  have swap (z : ℕ × ℕ) : z ∈ α ↔ z.swap ∈ α :=
    (show z ∈ α ↔ z ∈ α.transpose by rw [ha]).trans mem_transpose
  have T : HorizontalStrip β.transpose α := by
    refine ⟨fun z hz => (swap z).mpr (H.1 (mem_transpose.mp hz)),?_⟩
    intro u hu nu v hv nv eq
    have U := lost u.swap ((swap u).mp hu) (fun h => nu (mem_transpose.mpr h))
    have V := lost v.swap ((swap v).mp hv) (fun h => nv (mem_transpose.mpr h))
    apply Prod.swap_injective
    change u.swap.1 = v.swap.1 at eq
    rcases U with U|U <;> rcases V with V|V <;> rw [U,V] at eq ⊢ <;>
      first | exact False.elim (ij.ne eq) | exact False.elim (ij.ne eq.symm)
  have asym : β.transpose ≠ β := by
    intro E
    have aux (z : ℕ × ℕ) (hit : z ∈ α) (miss : z ∉ β) : z.2 = i ∨ z.2 = j := by
      have L := lost z.swap ((swap z).mp hit) (by rwa [←mem_transpose,E])
      exact L.imp (congrArg Prod.fst) (congrArg Prod.fst)
    rcases off with ⟨A,B⟩|⟨A,B⟩
    · exact (not_or.mpr ⟨A,B⟩) (aux x X (by simp [M]))
    exact (not_or.mpr ⟨A,B⟩) (aux y Y (by simp [M]))
  refine ⟨β.toPartition sz,?_⟩
  unfold GoodPair
  rw [show partitionDiagram (β.toPartition sz) = β from ofPartition_toPartition sz,interlacedBy_iff,interlacedBy_iff,←geometric_interlace,←geometric_interlace]
  refine ⟨⟨H,T,asym⟩,?_⟩
  intro k
  constructor
  · rintro ⟨hit,miss⟩
    exact (lost _ hit miss).imp (congrArg Prod.fst) (congrArg Prod.fst)
  rintro (rfl|rfl)
  · exact ⟨X,fun h => ((M x).mp h).2.1 rfl⟩
  exact ⟨Y,fun h => ((M y).mp h).1 rfl⟩

theorem pair_family {n : ℕ} {α : YoungDiagram} (size : α.card = n+2)
    (ha : α.transpose = α) :
    ∃ S : Finset (Nat.Partition n), S.card = (rowPairs α.rowLens).card ∧
      ∀ b ∈ S, GoodPair α b := by
  classical
  let L := rowPairs α.rowLens
  have K (z : ℕ × ℕ) (hz : z ∈ L) := pair_delete size ha (mem_filter.mp hz).2
  choose! f good E using K
  have inj : Set.InjOn f (↑L : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    have X : x.1 < x.2 := (mem_filter.mp hx).2.1
    have Y : y.1 < y.2 := (mem_filter.mp hy).2.1
    have V (k : ℕ) : k = x.1 ∨ k = x.2 ↔ k = y.1 ∨ k = y.2 := by
      rw [←E x hx,←E y hy,eq]
    have := V x.1
    have := V x.2
    exact Prod.ext (by omega) (by omega)
  refine ⟨L.image f,card_image_of_injOn inj,?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  exact good z hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem finite_pair_family {i : Fin 55} (h : 12 ≤ i.val) :
    ∃ S : Finset (Nat.Partition (i.val+8)), (finiteSource i).colLen 0 < S.card ∧
      ∀ b ∈ S, GoodPair (finiteSource i) b := by
  have table : ∀ j : Fin 55, 12 ≤ j.val →
      (finiteSourceRows j).length < (rowPairs (finiteSourceRows j)).card := by decide +kernel
  have pos : ∀ j : Fin 55, ∀ x ∈ finiteSourceRows j, 0 < x := by decide
  have E : (finiteSource i).rowLens = finiteSourceRows i :=
    rowLens_ofRowLens_eq_self (pos i)
  obtain ⟨S,sz,good⟩ := pair_family (n:=i.val+8) (finiteSource_card i) (finiteSource_self_conjugate i)
  refine ⟨S,?_,good⟩
  rw [sz,←length_rowLens,E]
  exact table i h

#print axioms finite_pair_family
end
end KiwiLean.S0047.CriticalHook
