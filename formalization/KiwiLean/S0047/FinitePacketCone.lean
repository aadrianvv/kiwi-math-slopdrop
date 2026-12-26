import KiwiLean.S0047.FinitePacketPrefix
import KiwiLean.S0047.FiniteTripleTransfer

/-! A signed packet transfer for arbitrary target height. The test only
uses gaps and prefix sums. The complementary shape is constructed
inside the proof, and its ordinary support uses actual word frequencies. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def GapFits (τ μ : YoungDiagram) : Prop :=
  ∀ i, i < τ.colLen 0 → μ.rowLen (i+1) + τ.rowLen i ≤ μ.rowLen i + τ.rowLen (i+1)

theorem gap_split {τ μ : YoungDiagram} (fit : GapFits τ μ) :
    ∃ ν : YoungDiagram, hAdd τ ν = μ ∧ ν.colLen 0 ≤ μ.colLen 0 := by
  have step (i : ℕ) : μ.rowLen (i+1)+τ.rowLen i ≤ μ.rowLen i+τ.rowLen (i+1) := by
    by_cases small : i < τ.colLen 0
    · exact fit i small
    rw [rowLen_zero_of_height_le τ (by omega : τ.colLen 0 ≤ i)]
    have := μ.rowLen_anti i (i+1) (by omega)
    omega
  have cover (i : ℕ) : τ.rowLen i ≤ μ.rowLen i := by
    suffices H : ∀ k j : ℕ, τ.colLen 0 ≤ j+k → τ.rowLen j ≤ μ.rowLen j from
      H (τ.colLen 0) i (by omega)
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [rowLen_zero_of_height_le τ (by omega : τ.colLen 0 ≤ j)]
      omega
    | succ k ih =>
      intro j hj
      have := ih (j+1) (by omega)
      have := step j
      omega
  let f (i : ℕ) := μ.rowLen i-τ.rowLen i
  have anti : Antitone f := antitone_nat_of_succ_le fun i => by
    have := step i
    unfold f
    omega
  let ν : YoungDiagram := {
    cells := μ.cells.filter fun z => z.2 < f z.1
    isLowerSet := by
      intro x y le hy
      simp only [Finset.mem_coe,mem_filter] at hy ⊢
      exact ⟨μ.isLowerSet le hy.1,lt_of_le_of_lt le.2 (hy.2.trans_le (anti le.1))⟩ }
  have V (i : ℕ) : ν.rowLen i = f i := by
    apply eq_of_forall_lt_iff
    intro j
    rw [←mem_iff_lt_rowLen]
    change (i,j) ∈ μ.cells.filter (fun z => z.2 < f z.1) ↔ _
    rw [mem_filter,mem_cells,mem_iff_lt_rowLen]
    exact and_iff_right_of_imp fun hj => hj.trans_le (Nat.sub_le ..)
  refine ⟨ν,?_,?_⟩
  · apply eq_of_rows
    intro i
    rw [hAdd_row,V]
    exact Nat.add_sub_of_le (cover i)
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (show (μ.colLen 0,0) ∈ ν from mem_iff_lt_colLen.mpr h)
  rw [V] at H
  have Z := rowLen_zero_of_height_le μ le_rfl
  unfold f at H
  omega

def PacketData (i : Fin 55) (s w : List ℕ) :=
  let v := restRows i s
  (s++v).Perm (finiteSourceRows i) ∧ (v = w ∨ ConjugateTable v w) ∧ 0 < w.sum ∧ ∀ x ∈ w, 0 < x

instance (i : Fin 55) (s w : List ℕ) : Decidable (PacketData i s w) := by
  unfold PacketData
  infer_instance

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem packet_transfer {i : Fin 55} {s w : List ℕ} {τ μ : YoungDiagram}
    (seed : Both (rowsShape s) τ) (data : PacketData i s w) (t : Tableau (i.val+10) μ)
    (fit : GapFits τ μ)
    (prefixes : ∀ k, 0 < k → k < μ.colLen 0 →
      ∃ b, packetBound w k b + rowPrefix τ k ≤ rowPrefix μ k) :
    Both (finiteSource i) μ := by
  let v := restRows i s
  obtain ⟨ν,E,height⟩ := gap_split fit
  obtain ⟨perm,turn,mass,pos⟩ := data
  have S : vAdd (rowsShape s) (rowsShape v) = finiteSource i := by
    rw [←rowsShape_append,rowsShape_perm perm,source_as_rows]
  have size : ν.card = w.sum := by
    have H := congrArg YoungDiagram.card E
    have A := congrArg YoungDiagram.card S
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [hAdd_card,Y] at H
    rw [vAdd_card,finiteSource_card] at A
    have C : (rowsShape v).card = w.sum := by
      rcases turn with T|T
      · change v = w at T
        rw [T,rowsShape,card_transpose,columnShape_card]
      rw [←card_transpose,source_turn T,rowsShape,card_transpose,columnShape_card]
    have K := (seed true).1
    omega
  have R : SomeSign (rowsShape w) ν := by
    apply ordinary_of_packet_bounds w pos mass size
    intro k hk hk'
    obtain ⟨b,hb⟩ := prefixes k hk (hk'.trans_le height)
    refine ⟨b,?_⟩
    rw [←E] at hb
    simp only [rowPrefix,hAdd_row,sum_add_distrib] at hb ⊢
    omega
  have B : SomeSign (rowsShape v) ν := by
    rcases turn with T|turn
    · change v = w at T
      rwa [T]
    obtain ⟨q,H⟩ := R
    rw [←source_turn turn] at H
    exact ⟨q,by simpa using H.source_transpose⟩
  have H := seed.vertical B
  rwa [S,E] at H

#print axioms gap_split
#print axioms packet_transfer
end
end KiwiLean.S0047.FiniteCore
