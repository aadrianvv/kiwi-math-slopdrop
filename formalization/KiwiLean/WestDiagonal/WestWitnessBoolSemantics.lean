import KiwiLean.WestDiagonal.WestActualWitnessBoolean
import KiwiLean.WestDiagonal.WestActualShortForm
import KiwiLean.WestDiagonal.WestActualWitnessReadKey

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 1500000

private theorem west_rev_zero (w : List Nat) : w.reverse[0]? = w.getLast? := by
  rw [← List.head?_reverse]
  cases w.reverse <;> rfl

theorem westWitnessBool_semantics {ord tops w : List Nat} {n D k r1 r2 r3 : Nat}
    (hk : 3≤k) (hD : D≤2) (hN : w.Nodup) (hL : w.length=k+1+D)
    (ht : TopPrefix w (tops.map (westMarkDecode n))) (hlen : 1+2*D≤tops.length)
    (hlast : ∀ a∈tops, (r1=a ↔ w.reverse[0]?=some (westMarkDecode n a)) ∧
      (r2=a ↔ w.reverse[1]?=some (westMarkDecode n a)) ∧
      (r3=a ↔ w.reverse[2]?=some (westMarkDecode n a)))
    (hbefore : ∀ a∈tops, ∀ b∈tops, ord.idxOf a < ord.idxOf b ↔
      BeforeKey w (westMarkDecode n a) (westMarkDecode n b)) :
    westWitnessBool ord tops D r1 r2 r3 = true ↔ CutoffShape k w := by
  have h0 (a : Nat) (ha : a∈tops) :
      r1=a ↔ w.getLast?=some (westMarkDecode n a) := by
    simpa [west_rev_zero] using (hlast a ha).1
  interval_cases D
  · obtain _ | ⟨M,tl⟩ := tops
    · simp at hlen
    have H : TopPrefix w [westMarkDecode n M] :=
      ht.truncate (L:=[westMarkDecode n M]) (R:=tl.map (westMarkDecode n))
    rw [cutoffShape_eq_zero hN H (by omega)]
    simpa [westWitnessBool] using h0 M (by simp)
  · obtain _ | ⟨M,tl⟩ := tops
    · simp at hlen
    obtain _ | ⟨a,tl⟩ := tl
    · simp at hlen
    obtain _ | ⟨b,tl⟩ := tl
    · simp at hlen
    have H : TopPrefix w [westMarkDecode n M,westMarkDecode n a,westMarkDecode n b] :=
      ht.truncate (L:=[westMarkDecode n M,westMarkDecode n a,westMarkDecode n b])
        (R:=tl.map (westMarkDecode n))
    rw [cutoffShape_eq_one hN H (by omega),penultimate_iff]
    simp [westWitnessBool,h0 M (by simp),h0 a (by simp),(hlast M (by simp)).2.1,
      hbefore M (by simp) b (by simp)]
  · obtain _ | ⟨M,tl⟩ := tops
    · simp at hlen
    obtain _ | ⟨a,tl⟩ := tl
    · simp at hlen
    obtain _ | ⟨b,tl⟩ := tl
    · simp at hlen
    obtain _ | ⟨c,tl⟩ := tl
    · simp at hlen
    obtain _ | ⟨e,tl⟩ := tl
    · simp at hlen
    have H : TopPrefix w [westMarkDecode n M,westMarkDecode n a,westMarkDecode n b,
        westMarkDecode n c,westMarkDecode n e] :=
      ht.truncate (L:=[westMarkDecode n M,westMarkDecode n a,westMarkDecode n b,
        westMarkDecode n c,westMarkDecode n e]) (R:=tl.map (westMarkDecode n))
    rw [cutoffShape_eq_two_positions hk hN H (by omega)]
    have hb' (x y : Nat) (hx : x∈M::a::b::c::e::tl) (hy : y∈M::a::b::c::e::tl) :
        ord.idxOf x < ord.idxOf y ↔ BeforeKey w (westMarkDecode n x) (westMarkDecode n y) :=
      hbefore x hx y hy
    have Elk : ∃ d, w.reverse[0]? = some d := by
      have HN : w≠[] := by intro q; simp [q] at hL
      exact ⟨w.getLast HN,by rw [west_rev_zero,List.getLast?_eq_some_getLast HN]⟩
    obtain ⟨d,hL0⟩ := Elk
    have R0 : (r1=b) ↔ d=westMarkDecode n b := by
      simpa [hL0] using (hlast b (by simp)).1
    have Hcond :
        (ord.idxOf M < ord.idxOf (if r1=b then c else b)) ↔
          BeforeKey w (westMarkDecode n M)
            (if d=westMarkDecode n b then westMarkDecode n c else westMarkDecode n b) := by
      by_cases h : r1=b
      · simp [h,R0.mp h,hb' M c (by simp) (by simp)]
      · simp [h,(R0.not).mp h,hb' M b (by simp) (by simp)]
    have Hcond' :
        (ord.idxOf M < ord.idxOf (if w.getLast? = some (westMarkDecode n b) then c else b)) ↔
          BeforeKey w (westMarkDecode n M)
            (if d=westMarkDecode n b then westMarkDecode n c else westMarkDecode n b) := by
      simpa only [← h0 b (by simp)] using Hcond
    simp [westWitnessBool,hL0,h0 M (by simp),h0 a (by simp),h0 b (by simp),
      (hlast M (by simp)).2.1,(hlast M (by simp)).2.2,(hlast a (by simp)).2.1,
      hb' M b (by simp) (by simp),hb' M a (by simp) (by simp),hb' a c (by simp) (by simp),
      hb' b M (by simp) (by simp),hb' a M (by simp) (by simp),
      hb' M c (by simp) (by simp),hb' M e (by simp) (by simp),
      Hcond',or_assoc,and_assoc]

#print axioms westWitnessBool_semantics
end KiwiLean.Wave56_7
