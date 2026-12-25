import KiwiLean.S0047.EnlargedTwelveResidualDirect
import KiwiLean.S0047.EnlargedStaircase
import KiwiLean.S0047.SignedSpecht

/-! Conditional signed endpoint for the residual band at parity index
twelve. The three inputs isolate the already separate physical transfer
arguments for marked tiles, direct cuts and twisted five-row cuts. No
geometric classifier or unchecked allocation is an input. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl ShortTail Greedy

/-- State the clearance calculation independently of the physical word
model. Both equations are definitional for Marked.tilesAway 23. -/
def Clearance (ps : List (ℕ × ℕ)) : Prop :=
  ∀ check : List (ℕ × ℕ) → ℕ → Bool,
    (∀ i, check [] i = true) →
    (∀ a b l i, check ((a,b)::l) i =
      (decide (b = 0 ∨ 4 ≤ i ∧ i+a+4 ≤ 23) && check l (i+a))) →
    check ps 0 = true

theorem slots_clear (x y z u v : ℕ) : Clearance (fiveSlots x y z u v) := by
  intro check nil cons
  norm_num [fiveSlots,cons,nil]

def source (r : ℕ) : YoungDiagram :=
  enlarged 12 (r/2) (1+r%2) (by decide) (by omega)

/-- The tableau-independent conclusion of each of the two Hall transfers. -/
def bothSigns (r : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ p : Bool, (source r).card = μ.card ∧
    ∀ (n : ℕ) (a : Tableau n (source r)) (t : Tableau n μ), 0 < signedMultiplicity a t p

/-- Specialization of the three transfer statements to the data used
here. Direct cuts use k=8 and empty prefix and loan lists. Twisted cuts
are only needed at radius 19, with all five leading rows of length 11. -/
structure Transfers {n : ℕ} (r : ℕ) (μ : YoungDiagram) (a : Tableau n (source r))
    (t : Tableau n μ) : Prop where
  tiles : ∀ ps l lo, certified μ r ps l lo → Clearance ps →
    ∀ p, 0 < signedMultiplicity a t p
  direct : ∀ (h₁ h₂ B : ℕ) (raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    3 ≤ h₁ → 2 ≤ h₂ → h₁::h₂::raw = μ.transpose.rowLens →
    B+5+deleted r raw = (staircase 8).card+r%2 → r%2 ≤ deleted r raw →
    Fits ys (xs.map (min 4)) → ys.sum = r → (∀ i ∈ ys, i ≤ 4) →
    (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) →
    allCuts (Demand.palette 12 8 r) [h₁-3,h₂-2] xs ys (remain xs ys) B → bothSigns r μ
  twisted : r = 19 → μ.card = (staircase 12).card + 2*19 →
    ∀ l ys : List ℕ, μ.rowLens = 11::11::11::11::11::l →
    Fits ys (l.map (min 4)) → ys.sum = 19 → (∀ i ∈ ys, i ≤ 4) →
    (∀ a k, a ≤ 4 → k ≤ (Demand.other 12).length → twistedCuts (remain l ys) a k) →
    bothSigns 19 μ

attribute [local irreducible] signedMultiplicity in
theorem signed_of_transfers {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (μ : YoungDiagram) (a : Tableau n (source (armRadius n))) (t : Tableau n μ)
    (maps : Transfers (armRadius n) μ a t)
    (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22)
    (head : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 ≤ 2*armRadius n+19)
    (lo : 9 ≤ μ.colLen 3) (hi : μ.colLen 3 ≤ 12) :
    ∀ p, 0 < signedMultiplicity a t p := by
  have E := index_decomposition hn
  have R := index_radius_window hn
  rw [hm] at E R
  have upper := R.2 (by decide)
  have size : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have area : μ.card = 78+2*armRadius n := size.trans E
  obtain ⟨x,y,z,u,v,l,lower,C⟩ | D | ⟨rad,W⟩ :=
    residual_routes μ (armRadius n) (by omega) area cut head lo hi
  · exact maps.tiles _ _ _ C (slots_clear x y z u v)
  · obtain ⟨h₁,h₂,B,raw,ys,H₁,H₂,cols,budget,pos,F,M,U,P,cuts⟩ := D
    have H := maps.direct h₁ h₂ B raw ys H₁ H₂ cols.symm budget pos F M U P cuts
    exact fun p => (H p).2 _ a t
  · obtain ⟨l,ys,rows,F,M,U,cuts⟩ := W
    have sz : μ.card = (staircase 12).card + 2*19 := by
      rw [staircase_card]
      rw [rad] at area
      exact area
    have H : bothSigns (armRadius n) μ := by
      rw [rad]
      exact maps.twisted rad sz l ys rows F M U cuts
    exact fun p => (H p).2 _ a t

#print axioms slots_clear
#print axioms signed_of_transfers
end
end KiwiLean.S0047.TwelveResidual
