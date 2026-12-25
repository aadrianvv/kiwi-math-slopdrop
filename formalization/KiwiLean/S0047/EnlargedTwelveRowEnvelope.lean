import KiwiLean.S0047.EnlargedTwelveHighClassifier
import KiwiLean.S0047.EnlargedAdaptiveClippedArea

/-! A single row envelope for every depth-four shape at index twelve.
Small Hall sets see three rows of length six and at least 42+r cells
in rows of length at most seven. Larger sets see every remaining cell
except possibly those in the parity row. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive ShortTail YoungDiagram

def demand12 (r a k : ℕ) :=
  bound (Demand.marked 12 r) (Demand.marked 12 r) a +
  bound (Demand.other 12) [10,5,4,4,4,4,3,3,3,3,2,2,2] k

def rowCuts (r f b c q v : ℕ) (rem : List ℕ) (a k : ℕ) : Prop :=
  let t := a+k
  demand12 r a k ≤ min t (f-6)+min t b+min t c+min t q+
    min k (v-r%2)+(rem.map (min t)).sum

private def envelope (r a k : ℕ) :=
  let t := a+k
  if t ≤ 7 then 3*min 6 t + concentrated 7 t (42+r)
  else 72+r-r%2-(7-k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem envelope_table : ∀ i : Fin 20, ∀ a : Fin 5, ∀ k : Fin 14,
    demand12 (i.val+1) a k ≤ envelope (i.val+1) a k := by decide +kernel

theorem row_envelope {r f b c q v : ℕ} (rem : List ℕ)
    (rp : 0 < r) (ru : r ≤ 20)
    (ab : b ≤ f) (bc : c ≤ b) (cq : q ≤ c) (qv : v ≤ q) (pos : 0 < v)
    (three : f+b+c ≤ 22) (four : 28 ≤ f+b+c+q)
    (mass : f+b+c+q+v+rem.sum = 78+r) (cap : ∀ i ∈ rem, i ≤ v)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 12).length) :
    rowCuts r f b c q v rem a k := by
  change k ≤ 13 at hk
  have K := envelope_table ⟨r-1,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [Nat.sub_add_cancel rp] at K
  apply K.trans
  have small : ∀ i ∈ rem, i ≤ 7 := fun i hi => (cap i hi).trans (by omega)
  dsimp only [envelope]
  split
  · have T := clipped_area_bound rem (by decide : 0 < 7) (by assumption : a+k ≤ 7)
      small (by omega : 42+r ≤ rem.sum)
    omega
  · have eq : rem.map (min (a+k)) = rem := by
      conv_rhs => rw [← List.map_id rem]
      exact List.map_congr_left (fun i hi => min_eq_right ((small i hi).trans (by omega)))
    rw [eq]
    omega

#print axioms row_envelope
end
end KiwiLean.S0047.TwelveResidual
