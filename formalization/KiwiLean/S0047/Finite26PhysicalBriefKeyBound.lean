import KiwiLean.S0047.Finite26PhysicalBriefData

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def largeCutKeys : List ℕ := [44739242,61516458,65710762,66759338,67021482,67087018,67103402,67106132,67107498,67108180,67108516,67108520,67108522,67108644,67108680,67108688,67108692,67108744,67108752,67108772,67108776,67108778,67108808,67108816,67108820,67108836,67108840,67108848]

def notLargeKey (v : List ℕ) : Bool := decide (NativeWeights.tenPartCode v ∉ largeCutKeys)

private theorem inspected_record (tab : Array (ℕ × ℤ)) (m : ℕ)
    (ledger : tab.toList.all (fun e => decide (e.2.toNat ≤ 34 ∨ e.1 ∈ largeCutKeys)) = true) :
    (tab[m]?.getD (0,0)).2.toNat ≤ 34 ∨ (tab[m]?.getD (0,0)).1 ∈ largeCutKeys := by
  cases h : tab[m]? with
  | none => exact Or.inl (by decide)
  | some e => exact of_decide_eq_true (List.all_eq_true.mp ledger e
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))

private theorem small_lookup (tab : Array (ℕ × ℤ)) (key : ℕ)
    (ledger : tab.toList.all (fun e => decide (e.2.toNat ≤ 34 ∨ e.1 ∈ largeCutKeys)) = true)
    (allowed : key ∉ largeCutKeys) (fuel l r : ℕ) :
    (NativeWeights.hintSearch tab key fuel l r).toNat ≤ 34 := by
  induction fuel generalizing l r with
  | zero => change (0 : ℕ) ≤ 34; decide
  | succ f ih =>
    rw [NativeWeights.hintSearch]
    by_cases hr : l < r
    · rw [ite_eq_left hr]
      let m := (l+r)/2
      let w := tab[m]?.getD (0,0)
      change (if w.1 = key then w.2 else if key < w.1 then
        NativeWeights.hintSearch tab key f l m else
        NativeWeights.hintSearch tab key f (m+1) r).toNat ≤ 34
      by_cases he : w.1 = key
      · rw [ite_eq_left he]
        exact (inspected_record tab m ledger).resolve_right (by change w.1 ∉ largeCutKeys; rw [he]; exact allowed)
      · rw [ite_eq_right he]
        split <;> apply ih
    · rw [ite_eq_right hr]
      decide


theorem limit_le_34_of_key (v : List ℕ) (h : notLargeKey v = true) : NativeSuffix.limit v ≤ 34 := by
  have hn : NativeWeights.tenPartCode v ∉ largeCutKeys := of_decide_eq_true h
  unfold NativeSuffix.limit NativeWeights.hintValue
  apply small_lookup _ _ ?_ hn
  decide +kernel

#print axioms limit_le_34_of_key

end
end KiwiLean.S0047.FiniteAtlas26.Physical
