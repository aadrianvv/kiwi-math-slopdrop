import KiwiLean.S0047.EnlargedTenSixSeeds

/-! The three leading profiles. In a long tail pivot first at its
second height, then at the largest height outside the five short
slots. At each step the smaller clipped sum is attained at an endpoint. -/
namespace KiwiLean.S0047.TenWide.Six
open Adaptive ShortTail TwelveResidual

def loads (r : ℕ) := if r = 16 then [4,4,4,2,2] else [4,4,3,3,3]
def clipped (q h t : ℕ) : List ℕ → ℕ → ℕ
  | [],M => Third.clip h t M
  | y::ys,M => min (min t (h-y) + clipped q h t ys (M-h))
                    (min t (q-y) + clipped q h t ys (M-q))

def step (r q h m t M : ℕ) : ℕ :=
  let rest := clipped m h t ((loads r).drop 2)
  min (min t (m-4)+min t (m-4)+rest (M-m-m))
      (min t (q-4)+min t (m-4)+rest (M-q-m))

def topBound (lo hi : List ℕ) (s t : ℕ) :=
  max ((lo.map (min t)).sum) (s-(hi.map (·-t)).sum)

def Test (r q : ℕ) (lo hi : List ℕ) :=
  ∀ i : Fin (hi.sum-lo.sum+1), ∀ j : Fin 9,
    let s := i.val+lo.sum
    let t := j.val
    let M := 50+r-s
    let B := topBound lo hi s t
    need r t ≤ B + Third.clip 5 t (M-r) ∧
    ∀ x : Fin 5, ∀ y : Fin (q-3), x.val ≤ y.val →
      need r t ≤ B + step r q (x.val+4) (y.val+4) t M

instance (r q : ℕ) (lo hi : List ℕ) : Decidable (Test r q lo hi) := by
  unfold Test
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem test16 : Test 16 9 [2,3,3,3] [3,4,4,4] := by decide +kernel
theorem test17eight : Test 17 8 [3,4,5,6] [6,5,6,7] := by decide +kernel
theorem test17nine : Test 17 9 [5,5,6,7] [7,5,6,7] := by decide +kernel

#print axioms test16
#print axioms test17eight
#print axioms test17nine
end KiwiLean.S0047.TenWide.Six
