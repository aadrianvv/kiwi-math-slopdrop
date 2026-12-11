import KiwiLean.WestDiagonal.WestTallyPrefixes
import KiwiLean.WestDiagonal.WestListSum
namespace KiwiLean.Wave56_7

def tallyBlockSum (a b : Nat) : Nat := ((tallyPrefixBlock a b).map fastTallyPrefix).sum

theorem tallyBlockSum_self (a : Nat) : tallyBlockSum a a = 0 := by
  have H : tallyPrefixBlock a a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hn,c,hc,d,hd,rfl⟩ := tallyPrefixBlock_mem.mp hp
    simp at hn
  simp [tallyBlockSum,H]

theorem tallyPrefixSum_blocks :
    (tallyPrefixes.map fastTallyPrefix).sum =
      ((tallyAlphabet.product tallyAlphabet).map (fun ab => tallyBlockSum ab.1 ab.2)).sum := by
  simp [tallyPrefixes,List.map_flatMap,westSumFlatMap,tallyBlockSum]

end KiwiLean.Wave56_7
