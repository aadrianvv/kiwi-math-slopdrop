import KiwiLean.R400.CyclicMajorant
import Init.Data.Range.Lemmas

/- Majorant-only acceptance tape. The original majorant declarations retain their names. -/
set_option autoImplicit false

namespace KiwiLean.R400.NumericTape

private noncomputable def firstTarget (t : ℕ) : ℚ := if t = 1 then 21 / 100 else 54 / 100

/-- A single actual cell replay and its two strict rational terminal bounds. -/
def CellAccepted (t k : ℕ) : Prop :=
  ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result ∧
    result.1 < firstTarget t ∧ result.2 < 25 / 1000

theorem cellAccepted_of_exact {t k : ℕ} {result : ℚ × ℚ}
    (exactReadout : replayMajorantCell t k = .ok result)
    (strict : result.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧ result.2 < 25 / 1000) :
    CellAccepted t k :=
  ⟨result, exactReadout, strict.1, strict.2⟩

private noncomputable def cellStep (t k : ℕ) (acc : ℚ × ℚ) : Except String (ForInStep (ℚ × ℚ)) := do
  let (a, b) ← replayMajorantCell t k
  pure (.yield (max acc.1 a, max acc.2 b))

private noncomputable def cellFinish (t : ℕ) (state : ℚ × ℚ) : Except String (ℕ × ℕ) := do
  if ¬(state.1 < firstTarget t ∧ state.2 < 25 / 1000) then throw "terminal cap failed"
  return (((10 ^ 6 : ℚ) * state.1).ceil.toNat, ((10 ^ 6 : ℚ) * state.2).ceil.toNat)

private theorem certifyMajorantCase_eq_fold (t : ℕ) :
    certifyMajorantCase t =
      (forIn (List.range 65) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) := by
  change (forIn ([:65] : Std.Legacy.Range) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) =
    (forIn (List.range 65) (0, 0) (cellStep t) >>= cellFinish t)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  rfl

private theorem cellFold_accepted (t : ℕ) (cells : List ℕ) (acc : ℚ × ℚ)
    (admissible : ∀ k ∈ cells, CellAccepted t k)
    (accFirst : acc.1 < firstTarget t) (accTail : acc.2 < 25 / 1000) :
    ∃ state, forIn cells acc (cellStep t) = .ok state ∧
      state.1 < firstTarget t ∧ state.2 < 25 / 1000 := by
  induction cells generalizing acc with
  | nil =>
    exact ⟨acc, rfl, accFirst, accTail⟩
  | cons k rest ih =>
    obtain ⟨⟨a,b⟩, h, ha, hb⟩ := admissible k List.mem_cons_self
    have others : ∀ m ∈ rest, CellAccepted t m :=
      fun m hm => admissible m (List.mem_cons_of_mem _ hm)
    obtain ⟨state, stateRun, stateFirst, stateTail⟩ :=
      ih (max acc.1 a, max acc.2 b) others (max_lt accFirst ha) (max_lt accTail hb)
    refine ⟨state, ?_, stateFirst, stateTail⟩
    rw [List.forIn_cons]
    unfold cellStep
    rw [h]
    exact stateRun

/-- Closing a case from exactly the 65 actual replay cells and their strict bounds. -/
theorem certifyMajorantCase_accepted_of_cells (t : ℕ) (cells : ∀ k : Fin 65, CellAccepted t k) :
    ∃ result, certifyMajorantCase t = .ok result := by
  have capPos : 0 < firstTarget t := by
    unfold firstTarget
    split <;> norm_num
  obtain ⟨state, run, first, tail⟩ := cellFold_accepted t (List.range 65) (0, 0)
    (fun k h => cells ⟨k, List.mem_range.mp h⟩) capPos (by norm_num)
  rw [certifyMajorantCase_eq_fold, run]
  change ∃ result, cellFinish t state = .ok result
  refine ⟨(((10 ^ 6 : ℚ) * state.1).ceil.toNat, ((10 ^ 6 : ℚ) * state.2).ceil.toNat), ?_⟩
  simp [cellFinish, first, tail]
  rfl

end KiwiLean.R400.NumericTape
