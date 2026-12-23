module

public import KiwiLean.S0696.Delete

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

variable {D M : ℕ}

def tripartiteAdjVec (B C : Finset (Fin D → ZMod M)) (v w : Vertex D M) : Prop :=
  match v.tag, w.tag with
  | .A, .B => ∃ b ∈ B, w.coord = v.coord + b
  | .B, .A => ∃ b ∈ B, v.coord = w.coord + b
  | .B, .D => ∃ b ∈ B, w.coord = v.coord + b
  | .D, .B => ∃ b ∈ B, v.coord = w.coord + b
  | .A, .D => ∃ c ∈ C, w.coord = v.coord + c
  | .D, .A => ∃ c ∈ C, v.coord = w.coord + c
  | _, _ => False

def tripartiteGraphVec (B C : Finset (Fin D → ZMod M)) : SimpleGraph (Vertex D M) where
  Adj := tripartiteAdjVec B C
  symm := ⟨by
    intro v w h
    rcases v with ⟨tv, x, hx⟩
    rcases w with ⟨tw, y, hy⟩
    cases tv <;> cases tw <;> simp_all [tripartiteAdjVec]⟩
  loopless := ⟨by
    intro v h
    rcases v with ⟨tv, x, hx⟩
    cases tv <;> simp [tripartiteAdjVec] at h⟩

def s0696Graph (D : ℕ) : SimpleGraph (Vertex D (2 * D + 1)) :=
  tripartiteGraphVec (deletedModGraySet D) (deletedModCycleSumSet D)

lemma coordSum_cycleVec (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    coordSum (modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)) = permSum D (2 * D + 1) := by
  obtain ⟨σ, hσ⟩ := exists_permVec_cycleVec D i
  rw [hσ]
  exact coordSum_permVecMod σ

lemma coordSum_cycleSum (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    coordSum (modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i)) =
      2 * permSum D (2 * D + 1) := by
  rw [cycleSum, modVec_add, coordSum_add, coordSum_cycleVec, coordSum_cycleVec]
  ring

lemma mem_deletedModGraySet_index (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) ∈ deletedModGraySet D := by
  rw [deletedModGraySet, List.mem_toFinset]
  apply List.mem_map.mpr
  exact ⟨i, List.mem_finRange i, rfl⟩

lemma mem_deletedModCycleSumSet_index (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i) ∈ deletedModCycleSumSet D := by
  rw [deletedModCycleSumSet, List.mem_toFinset]
  apply List.mem_map.mpr
  exact ⟨i, List.mem_finRange i, rfl⟩

lemma mem_deletedModGraySet_iff {x : Fin D → ZMod (2 * D + 1)} :
    x ∈ deletedModGraySet D ↔ ∃ i, modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) = x := by
  constructor
  · intro h
    rw [deletedModGraySet, List.mem_toFinset, modGrayVectors, List.mem_map] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mem_deletedModGraySet_index D i

lemma mem_deletedModCycleSumSet_iff {x : Fin D → ZMod (2 * D + 1)} :
    x ∈ deletedModCycleSumSet D ↔
      ∃ i, modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) i) = x := by
  constructor
  · intro h
    rw [deletedModCycleSumSet, List.mem_toFinset, modCycleSums, List.mem_map] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mem_deletedModCycleSumSet_index D i

lemma exists_permVecMod_cycleVec (D : ℕ) (i : Fin (deletedGrayVectors D).length) :
    ∃ σ, modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      permVecMod (2 * D + 1) σ := by
  obtain ⟨σ, hσ⟩ := exists_permVec_cycleVec D i
  exact ⟨σ, congrArg (modVec (2 * D + 1)) hσ⟩

structure OrderedTriangle (D : ℕ) where
  x : Fin D → ZMod (2 * D + 1)
  hx : coordSum x = 0
  i : Fin ((deletedGrayVectors D).length)
  j : Fin ((deletedGrayVectors D).length)

def OrderedTriangle.a (t : OrderedTriangle D) : Vertex D (2 * D + 1) :=
  ⟨.A, t.x, t.hx⟩

def OrderedTriangle.b (t : OrderedTriangle D) : Vertex D (2 * D + 1) := by
  refine ⟨.B, t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i), ?_⟩
  change coordSum (t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i)) =
    permSum D (2 * D + 1)
  rw [coordSum_add, t.hx, coordSum_cycleVec]
  ring

def OrderedTriangle.d (t : OrderedTriangle D) : Vertex D (2 * D + 1) := by
  refine ⟨.D, t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j), ?_⟩
  change coordSum (t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j)) =
    2 * permSum D (2 * D + 1)
  rw [coordSum_add, t.hx, coordSum_cycleSum]
  ring

lemma orderedTriangle_ab_adj (t : OrderedTriangle D) :
    (s0696Graph D).Adj t.a t.b := by
  change ∃ b ∈ deletedModGraySet D, t.b.coord = t.a.coord + b
  exact ⟨_, mem_deletedModGraySet_index D t.i, rfl⟩

lemma orderedTriangle_ad_adj (t : OrderedTriangle D) :
    (s0696Graph D).Adj t.a t.d := by
  change ∃ c ∈ deletedModCycleSumSet D, t.d.coord = t.a.coord + c
  exact ⟨_, mem_deletedModCycleSumSet_index D t.j, rfl⟩

lemma orderedTriangle_adjacencies_iff (t : OrderedTriangle D) (hd : 3 ≤ D) :
    (s0696Graph D).Adj t.a t.b ∧ (s0696Graph D).Adj t.b t.d ∧ (s0696Graph D).Adj t.a t.d ↔
      ∃ k, (t.i = t.j ∧ k = next t.j) ∨ (t.i = next t.j ∧ k = t.j) := by
  constructor
  · rintro ⟨hab, hbd, had⟩
    change ∃ b ∈ deletedModGraySet D, t.d.coord = t.b.coord + b at hbd
    obtain ⟨b, hb, heq⟩ := hbd
    obtain ⟨k, rfl⟩ := mem_deletedModGraySet_iff.mp hb
    have hsum : modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j) =
        modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) := by
      apply add_left_cancel (a := t.x)
      calc
        t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j) = t.d.coord := rfl
        _ = t.b.coord + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) := heq
        _ = (t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i)) +
            modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) := rfl
        _ = t.x + (modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i) +
            modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k)) := add_assoc _ _ _
    have hu := modCycleSum_unique D hd t.j _ _
      (exists_permVecMod_cycleVec D t.i) (exists_permVecMod_cycleVec D k) hsum.symm
    rcases hu with ⟨hi, hk⟩ | ⟨hi, hk⟩
    · exact ⟨k, Or.inl ⟨modCycleVec_injective D hi, modCycleVec_injective D hk⟩⟩
    · exact ⟨k, Or.inr ⟨modCycleVec_injective D hi, modCycleVec_injective D hk⟩⟩
  · rintro ⟨k, h | h⟩
    · rcases h with ⟨hij, hjk⟩
      refine ⟨orderedTriangle_ab_adj t, ?_, orderedTriangle_ad_adj t⟩
      change ∃ b ∈ deletedModGraySet D, t.d.coord = t.b.coord + b
      refine ⟨_, mem_deletedModGraySet_index D (next t.j), ?_⟩
      change t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j) =
        (t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i)) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next t.j))
      rw [hij]
      simp [cycleSum, modVec_add, add_assoc]
    · rcases h with ⟨hij, hjk⟩
      refine ⟨orderedTriangle_ab_adj t, ?_, orderedTriangle_ad_adj t⟩
      change ∃ b ∈ deletedModGraySet D, t.d.coord = t.b.coord + b
      refine ⟨_, mem_deletedModGraySet_index D t.j, ?_⟩
      change t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j) =
        (t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i)) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.j)
      rw [hij]
      simp [cycleSum, modVec_add, add_comm, add_left_comm]

lemma orderedTriangle_adjacencies_iff_index (t : OrderedTriangle D) (hd : 3 ≤ D) :
    (s0696Graph D).Adj t.a t.b ∧ (s0696Graph D).Adj t.b t.d ∧ (s0696Graph D).Adj t.a t.d ↔
      t.i = t.j ∨ t.i = next t.j := by
  rw [orderedTriangle_adjacencies_iff t hd]
  constructor
  · rintro ⟨k, h | h⟩
    · exact Or.inl h.1
    · exact Or.inr h.1
  · intro h
    rcases h with h | h
    · exact ⟨next t.j, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨t.j, Or.inr ⟨h, rfl⟩⟩

end

end KiwiLean.S0696
