import KiwiLean.S0047.EnlargedTwistedIntermediateCutCheck

namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

def depthFourRows (m : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if m=10 then [(6,6,6,6)] else [(10,6,6,6),(9,7,6,6),(8,8,6,6),(8,7,7,6),(7,7,7,7),(8,7,7,7)]

lemma depth_four_rows_mem {m f b c q : ℕ} (hm:m=10∨m=12)
    (bc:c≤b) (bf:b≤f) (cq:q≤c) (W3:f+b+c≤2*m-2)
    (W4:2*m+4≤f+b+c+q) : (f,b,c,q) ∈ depthFourRows m := by
  rcases hm with rfl|rfl <;> simp [depthFourRows] <;> omega

def depthFourHall (m r f b c q v a k : ℕ) : Bool :=
  let t:=a+k
  let H:=triangle m+r-f-b-c-q-v
  decide (exactCutBound (Demand.marked m r) a + exactCutBound (Demand.other m) k ≤
    min t (f-6)+min t b+min t c+min t q+min k (v-r%2)+H/v*min t v+min t (H%v))

def depthFourCheck (m r : ℕ) : Bool :=
  (depthFourRows m).all fun p =>
    let (f,b,c,q):=p
    (List.range q).all fun v0 =>
      let v:=v0+1
      let H:=triangle m+r-f-b-c-q-v
      decide (max 4 v*(r+4)≤4*(H+r)) &&
      (List.range 5).all fun a =>
        (List.range ((Demand.other m).length+1)).all fun k =>
          depthFourHall m r f b c q v a k

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth_four_check10 (r:ℕ) (lo:0<r) (hi:r≤17) : depthFourCheck 10 r=true := by
  interval_cases r <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth_four_check12a (r:ℕ) (lo:0<r) (hi:r≤5) : depthFourCheck 12 r=true := by
  interval_cases r <;> decide +kernel

end KiwiLean.S0047.ShortTail
