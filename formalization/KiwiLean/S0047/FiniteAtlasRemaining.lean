import KiwiLean.S0047.EnlargedAllOptimal
import KiwiLean.S0047.FiniteStripInduction
import KiwiLean.S0047.FiniteTrianglePeelActual
import KiwiLean.S0047.FiniteAtlas16
import KiwiLean.S0047.FiniteAtlas17
import KiwiLean.S0047.FiniteAtlas18
import KiwiLean.S0047.FiniteAtlas19

/-! A reduction of all degrees from fifteen. Ordinary staircases settle
36, 45 and 55 directly and none of these indices is a strip donor.
Only the residual finite targets need a separate double occurrence. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

def Goal (n : ℕ) := ∃ (α : YoungDiagram) (a : Tableau n α), OptimalSplitSource a

theorem at_staircase {n m : ℕ} (hm : 8 ≤ m) (degree : m*(m+1)/2 = n) : Goal n := by
  have E : (staircase m).card = n := (staircase_card m).trans degree
  rw [←E]
  exact ⟨_,_,staircase_complete hm⟩

def Active (i : Fin 55) : Prop :=
  i.val+10 ≠ 36 ∧ i.val+10 ≠ 45 ∧ i.val+10 ≠ 55

instance (i : Fin 55) : Decidable (Active i) := by unfold Active;infer_instance

theorem donors : ∀ s : Fin 49, Active (stripDonor s) := by decide +kernel

theorem outside_active {n : ℕ} (H : n = 36 ∨ n = 45 ∨ n = 55) : Goal n := by
  rcases H with rfl|rfl|rfl
  · exact at_staircase (m:=8) le_rfl (by decide)
  · exact at_staircase (m:=9) (by decide) (by decide)
  · exact at_staircase (m:=10) (by decide) (by decide)

def Interior (i : Fin 55) (g : ℕ) : Prop :=
  ∀ (a : Tableau (i.val+10) (finiteSource i)) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ), ExteriorRequired μ → 3 ≤ μ.colLen 0 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+g →
    (∀ s : Fin 23, triIndex s = i → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap s) →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_of_interior {i : Fin 55} {g : ℕ} (h : Interior i g) : Narrow i g := by
  intro a μ t req height thin
  by_cases small : ∀ s : Fin 23, triIndex s = i → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap s
  · exact h a t req height thin small
  push Not at small
  obtain ⟨s,rfl,wide⟩ := small
  have H := finite_staircase_strip s μ t (by omega) (by omega) height
  exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩

def Remaining (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    Interior (stripIndex s) (stripGap s)

theorem from_remaining {k : ℕ} (kl : 6 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (rest : Remaining k) (n : ℕ) (hn : 15 ≤ n) : Goal n := by
  by_cases high : 65 ≤ n
  · exact split_square_from_sixty_five n high
  by_cases special : n = 36 ∨ n = 45 ∨ n = 55
  · exact outside_active special
  let i : Fin 55 := ⟨n-10,by omega⟩
  have E : i.val+10 = n := Nat.sub_add_cancel (by omega)
  have active : Active i := by unfold Active;omega
  have H := strip_induction_subset Active (fun s _ => donors s) kl
    (fun j lo up _ => base j lo up) (fun s up act => narrow_of_interior (rest s up act))
    i (by omega) active
  rw [←E]
  exact ⟨_,_,H (canonicalTableau _ (finiteSource_card i))⟩

theorem base18 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 8) : Solved i := by
  have eq : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases eq with rfl|rfl|rfl|rfl
  · exact FiniteAtlas15.degree_15_optimal
  · exact FiniteAtlas16.degree_16_optimal
  · exact FiniteAtlas17.degree_17_optimal
  · exact FiniteAtlas18.degree_18_optimal

theorem from_eighteen (rest : Remaining 8) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_remaining (by decide) base18 rest n hn

theorem base19 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 9) : Solved i := by
  by_cases h : i.val ≤ 8
  · exact base18 i lo h
  have E : i = 9 := by omega
  subst i
  exact FiniteAtlas19.degree_19_optimal

theorem from_nineteen (rest : Remaining 9) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_remaining (by decide) base19 rest n hn

#print axioms outside_active
#print axioms narrow_of_interior
#print axioms from_nineteen
end
end KiwiLean.S0047.FiniteCore
