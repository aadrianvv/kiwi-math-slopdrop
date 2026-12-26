import KiwiLean.S0047.FiniteBlockSkewLayers

/-! No degree-d class table is necessary for the small-block argument:
every nonzero coefficient lies at the end of one actual short chain of
rim removals. Each individual layer considers at most the current height
possible endpoints (sparseLower_card_le). -/
namespace KiwiLean.S0047.BlockSkew
open Finset

def frontier (d : ℕ) (u : List ℕ) : List ℕ → Finset (List ℕ)
  | [] => {u}
  | _::s => (sparseLower u (s.sum+d)).biUnion fun w => frontier d w s

theorem coeff_zero_off {d : ℕ} (u s b : List ℕ) (off : b∉frontier d u s) :
    coeff d u s b=0 := by
  induction s generalizing u with
  | nil =>
    have ne : u≠b := by intro h; exact off (by simp [frontier,h])
    simp [coeff,ne]
  | cons k s ih =>
    simp only [coeff]
    apply Finset.sum_eq_zero
    intro w hw
    have H : b∉frontier d w s := fun hb => off (Finset.mem_biUnion.mpr ⟨w,hw,hb⟩)
    rw [ih w H,mul_zero]

theorem frontier_subset {d : ℕ} (u s : List ℕ) (hu : validRows u (s.sum+d) (s.sum+d)) :
    frontier d u s⊆(partitionRows d d).toFinset := by
  induction s generalizing u with
  | nil =>
    intro b hb
    obtain rfl : b=u := Finset.mem_singleton.mp hb
    exact List.mem_toFinset.mpr ((mem_partitionRows _ _ _).mpr (by simpa using hu))
  | cons k s ih =>
    intro b hb
    obtain ⟨w,hw,hb⟩ := Finset.mem_biUnion.mp hb
    exact ih w (Finset.mem_filter.mp hw).2.1 hb

theorem mn_append_frontier (u s t : List ℕ) (hu : validRows u (s.sum+t.sum) (s.sum+t.sum)) :
    mnRows u (s++t) = ∑ b∈frontier t.sum u s, coeff t.sum u s b * mnRows b t := by
  rw [mn_append _ _ _ hu]
  symm
  apply Finset.sum_subset (frontier_subset u s hu)
  intro b _ off
  rw [coeff_zero_off u s b off,zero_mul]

#print axioms mn_append_frontier
end KiwiLean.S0047.BlockSkew
