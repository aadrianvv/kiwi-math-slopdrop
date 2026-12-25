import KiwiLean.S0047.EnlargedTenDepthThreeCuts

/-! Two-row crossing at ten. After the five-column prefix, either
enough columns of height four remain for the displayed loads, or all
of them are used in full. The endpoint calculation below considers
only two possible heights for each of the at most five active slots. -/
namespace KiwiLean.S0047.TenWide.PairCuts
open ShortTail Greedy Adaptive TwelveResidual

def ds (r : ℕ) := Demand.palette 10 8 r
def need (r t : ℕ) := bound (ds r) (ds r) t

def loads : ℕ → List ℕ
  | 11 => [4,4,3]
  | 12 => [4,4,4]
  | 13 => [4,3,3,3]
  | 14 => [4,4,3,3]
  | 15 => [4,4,4,3]
  | 16 => [4,4,4,4]
  | _ => [4,4,3,3,3]

def clipped (h t : ℕ) : List ℕ → ℕ → ℕ
  | [],M => Third.clip h t M
  | y::ys,M => min (min t (h-y) + clipped h t ys (M-h))
                    (min t (7-y) + clipped h t ys (M-7))

def Data (xs : List ℕ) (r : ℕ) : Prop :=
  ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → ys.count j%2=0) ∧
    ∀ t, t ≤ 4 → waste xs ys t + need r t ≤ (ds r).sum ∧
      need r t ≤ min t 3 + 4*t + ((remain xs ys).map (min t)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tables : ∀ i : Fin 7, ∀ j : Fin 5,
    let r := i.val+11
    let t := j.val
    (4-t)*5 + need r t ≤ (ds r).sum ∧
    (∀ s : Fin 4, need r t ≤ min t 3 + 4*t + clipped (s.val+4) t (loads r) (42-r%2*7)) ∧
    (∀ k : Fin 5, 4*k.val ≤ r →
      (3-t)*k.val + (2-t)*(13-k.val) + need r t ≤ (ds r).sum) ∧
    need r t ≤ min t 3 + 4*t + Third.clip 3 t (42-r%2*7-r) := by decide +kernel

theorem load_bounds {r : ℕ} (rp : 11 ≤ r) (ru : r ≤ 17) :
    (loads r).sum = r ∧ (loads r).length ≤ 5 ∧
    (∀ i ∈ loads r, 3 ≤ i ∧ i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → (loads r).count j%2=0) ∧
    (∀ k, k < (loads r).length → 4*k ≤ r) := by
  interval_cases r <;> refine ⟨by decide,by decide,by decide,?_,?_⟩
  all_goals first | (intro k hk;simp only [loads,List.length_cons,List.length_nil] at hk;omega) | (left;decide) | (right;intro j jp ju;interval_cases j <;> decide)

#print axioms tables
#print axioms load_bounds
end KiwiLean.S0047.TenWide.PairCuts
