module

public import KiwiLean.S0714.Dimension

@[expose] public section

namespace KiwiLean.S0714

open Elem Relation

noncomputable section

def diamondRankA {W : Type} : Elem W → ℕ
  | x _ => 0
  | base _ => 1
  | y _ => 2
  | z _ => 3

def diamondRankB {W : Type} : Elem W → ℕ
  | x _ => 0
  | y _ => 1
  | base _ => 2
  | z _ => 3

noncomputable def diamondOrderA {W : Type} {B : Set (Elem W)} (w : W)
    (hB : ∀ a ∈ B, InDiamond w a) : RankedOrder B :=
  RankedOrder.ofInjective (fun a => diamondRankA a.val) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    have ha' := hB a ha
    have hb' := hB b hb
    change diamondRankA a = diamondRankA b at hab
    cases a <;> cases b <;> simp_all [InDiamond, diamondRankA])

noncomputable def diamondOrderB {W : Type} {B : Set (Elem W)} (w : W)
    (hB : ∀ a ∈ B, InDiamond w a) : RankedOrder B :=
  RankedOrder.ofInjective (fun a => diamondRankB a.val) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    have ha' := hB a ha
    have hb' := hB b hb
    change diamondRankB a = diamondRankB b at hab
    cases a <;> cases b <;> simp_all [InDiamond, diamondRankB])

noncomputable def diamondOrders {W : Type} {B : Set (Elem W)} (w : W)
    (hB : ∀ a ∈ B, InDiamond w a) (i : Fin 2) : RankedOrder B :=
  if i = 0 then diamondOrderA w hB else diamondOrderB w hB

theorem diamondRealizer {W : Type} [PartialOrder W] {B : Set (Elem W)} {w : W}
    (hB : ∀ a ∈ B, InDiamond w a) :
    IsRealizer (fun a b : B => a.val ≤ b.val) (diamondOrders w hB) := by
  constructor
  · intro i a b hab
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have ha' := hB a ha
    have hb' := hB b hb
    change Elem.le a b at hab
    fin_cases i
    · change diamondRankA a ≤ diamondRankA b
      cases a <;> cases b <;> simp_all [InDiamond, diamondRankA, Elem.le]
    · change diamondRankB a ≤ diamondRankB b
      cases a <;> cases b <;> simp_all [InDiamond, diamondRankB, Elem.le]
  · intro a b hab
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have ha' := hB a ha
    have hb' := hB b hb
    have hA := hab 0
    have hB' := hab 1
    change diamondRankA a ≤ diamondRankA b at hA
    change diamondRankB a ≤ diamondRankB b at hB'
    change Elem.le a b
    cases a <;> cases b <;>
      simp_all [InDiamond, diamondRankA, diamondRankB, Elem.le]

theorem blockDimensionLe_grid (d N : ℕ) (hd : 2 ≤ d) :
    BlockDimensionLe (Elem (Grid d N)) d := by
  intro B hBlock
  rcases biconnected_subset_base_or_diamond hBlock.1 with hbase | ⟨w, hw⟩
  · exact ⟨d, le_rfl, ⟨baseBlockOrder hbase, baseBlockRealizer hbase⟩⟩
  · exact ⟨2, hd, ⟨diamondOrders w hw, diamondRealizer hw⟩⟩

end

end KiwiLean.S0714
