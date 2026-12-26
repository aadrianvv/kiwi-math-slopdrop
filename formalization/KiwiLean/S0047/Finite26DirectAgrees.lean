import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteOracle26NativeChars

namespace KiwiLean.S0047.FiniteAtlas26.Compact

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem ten_code_agrees (u : List ℕ) :
    NativeChars.tenPartCode u = tenPartCode u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [NativeChars.tenPartCode, tenPartCode, ih]

private theorem ten_rank_agrees (u : List ℕ) :
    NativeChars.tenCharRank u = tenCharRank u := by
  unfold NativeChars.tenCharRank tenCharRank
  rw [ten_code_agrees]
  rfl'

private theorem ten_agrees (u c : List ℕ) :
    NativeChars.tenChar u c = tenChar u c := by
  unfold NativeChars.tenChar tenChar
  rw [ten_rank_agrees, ten_rank_agrees]
  rfl'

private theorem dimension_agrees (u : List ℕ) :
    NativeChars.listDimension u = listDimension u := by rfl

private theorem rim_agrees (F : List ℕ → ℤ) (u : List ℕ) (k : ℕ) :
    NativeChars.listRim F u k = listRim F u k := by rfl

/-- The portable integer recursion is the canonical checked character recursion. -/
theorem direct_agrees : NativeChars.directEndpoint = directEndpoint := by
  funext u c
  induction c generalizing u with
  | nil =>
    rw [NativeChars.directEndpoint.eq_def u [], directEndpoint.eq_def u []]
    exact ten_agrees u []
  | cons k c ih =>
    rw [NativeChars.directEndpoint.eq_def u (k :: c), directEndpoint.eq_def u (k :: c)]
    simp only [ih, ten_agrees, dimension_agrees, rim_agrees]

#print axioms direct_agrees

end
end KiwiLean.S0047.FiniteAtlas26.Compact
