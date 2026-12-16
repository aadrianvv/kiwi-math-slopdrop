import KiwiLean.R404.TriangularShieldWindows

/-! R404 §8, the literal finite shield tests form a PatchSkeleton.
Color separation, the total number of requirements, and the number
of requirements touched by either local test are checked here.
Ordinary crossing probabilities and the planar shielding conclusion
are separate, not assumed as a "good-record" or moment inequality. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

structure LiteralShieldTests (k l : ℕ) where
  root : SupportedColorTest
  opened : ShieldOpenIndex → SupportedColorTest
  closed : ShieldClosedIndex → SupportedColorTest
  increasingRoot : IncreasingColors root.event
  increasingOpen : ∀ i, IncreasingColors (opened i).event
  decreasingClosed : ∀ j, DownwardColors (closed j).event
  rootSupport : (root.sites : Set Site) ⊆ shieldRootWindow l
  openSupport : ∀ i ∈ shieldOpenIndices k, ((opened i).sites : Set Site) ⊆ shieldOpenWindow l i
  closedSupport : ∀ j ∈ shieldClosedIndices k, ((closed j).sites : Set Site) ⊆ shieldClosedWindow k l j

namespace LiteralShieldTests

variable {k l : ℕ} (T : LiteralShieldTests k l)

private def restrictTests {ι : Type*} (A : ι → SupportedColorTest) (S : Finset ι) (i : ι) :
    SupportedColorTest :=
  if i ∈ S then A i else SupportedColorTest.allOf A ∅

private theorem restrictTests_increasing {ι : Type*} {A : ι → SupportedColorTest}
    (h : ∀ i, IncreasingColors (A i).event) (S : Finset ι) (i : ι) :
    IncreasingColors (restrictTests A S i).event := by
  by_cases hi : i ∈ S
  · simpa only [restrictTests,ite_eq_left hi] using h i
  · simpa only [restrictTests,ite_eq_right hi] using SupportedColorTest.allOf_increasing ∅ h

private theorem restrictTests_decreasing {ι : Type*} {A : ι → SupportedColorTest}
    (h : ∀ i, DownwardColors (A i).event) (S : Finset ι) (i : ι) :
    DownwardColors (restrictTests A S i).event := by
  by_cases hi : i ∈ S
  · simpa only [restrictTests,ite_eq_left hi] using h i
  · simpa only [restrictTests,ite_eq_right hi] using SupportedColorTest.allOf_decreasing ∅ h

def skeleton (hk : 0 < k) (hl : 0 < l) : PatchSkeleton ShieldOpenIndex ShieldClosedIndex where
  rootJoin := T.root
  opened := restrictTests T.opened (shieldOpenIndices k)
  closed := restrictTests T.closed (shieldClosedIndices k)
  incRoot := T.increasingRoot
  incOpen := restrictTests_increasing T.increasingOpen _
  decClosed := restrictTests_decreasing T.decreasingClosed _
  colorsSeparateRoot j := by
    by_cases hj : j ∈ shieldClosedIndices k
    · simp only [restrictTests,ite_eq_left hj]
      apply Finset.disjoint_left.mpr
      intro z h₁ h₂
      exact Set.disjoint_left.mp (shieldClosedWindow_disjoint_central (l := l) hl hj)
        (shieldRootWindow_subset_central hk (T.rootSupport h₁)) (T.closedSupport j hj h₂)
    · simp [restrictTests,hj,SupportedColorTest.allOf]
  colorsSeparate i j := by
    by_cases hi : i ∈ shieldOpenIndices k
    · by_cases hj : j ∈ shieldClosedIndices k
      · simp only [restrictTests,ite_eq_left hi,ite_eq_left hj]
        apply Finset.disjoint_left.mpr
        intro z h₁ h₂
        exact Set.disjoint_left.mp (shieldClosedWindow_disjoint_central (l := l) hl hj)
          (shieldOpenWindow_subset_central hi (T.openSupport i hi h₁)) (T.closedSupport j hj h₂)
      · simp [restrictTests,hi,hj,SupportedColorTest.allOf]
    · simp [restrictTests,hi,SupportedColorTest.allOf]

theorem skeleton_opened_eq (hk : 0 < k) (hl : 0 < l) {i : ShieldOpenIndex}
    (hi : i ∈ shieldOpenIndices k) : (T.skeleton hk hl).opened i = T.opened i := by
  simp only [skeleton,restrictTests,ite_eq_left hi]

theorem skeleton_closed_eq (hk : 0 < k) (hl : 0 < l) {j : ShieldClosedIndex}
    (hj : j ∈ shieldClosedIndices k) : (T.skeleton hk hl).closed j = T.closed j := by
  simp only [skeleton,restrictTests,ite_eq_left hj]

local instance (priority := 2000) : DecidableEq ShieldOpenIndex := Classical.decEq _
local instance (priority := 2000) : DecidableEq ShieldClosedIndex := Classical.decEq _

theorem skeleton_drop_bounds (hk : 0 < k) (hl : 0 < l) :
    let D := T.skeleton hk hl
    let F := shieldOpenIndices k
    let G := shieldClosedIndices k
    ((F \ D.retainOpen F (reservoirAnchorPatchTestSites l)).card+
      (G \ D.retainClosed G (reservoirAnchorPatchTestSites l)).card ≤ 368) ∧
    ∀ j : Site, (F \ D.retainOpen F (reservoirRemotePatchTestSites l j)).card+
      (G \ D.retainClosed G (reservoirRemotePatchTestSites l j)).card ≤ 368 := by
  let D := T.skeleton hk hl
  have H := D.local_patch_drop_bounds_of_family_placement hl (shieldOpenIndices k)
    (shieldClosedIndices k) shieldOpenPosition (shieldClosedPosition k) 10
    (fun i hi w hw => shieldOpenWindow_first_coord (T.openSupport i hi (by
      rwa [T.skeleton_opened_eq hk hl hi] at hw)))
    (fun j hj w hw => shieldClosedWindow_first_coord (T.closedSupport j hj (by
      rwa [T.skeleton_closed_eq hk hl hj] at hw)))
  dsimp only at H
  rw [show (2*((2+6)*(2*(10+1)+1)):ℕ) = 368 by decide] at H
  exact H

end LiteralShieldTests

#print axioms LiteralShieldTests.skeleton
#print axioms LiteralShieldTests.skeleton_drop_bounds

end KiwiLean.R404.Triangular

