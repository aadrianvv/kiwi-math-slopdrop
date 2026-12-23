import KiwiLean.S0012.Visibility
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Every forbidden higher-rank observation from a marked stem has to exit
through one of only length(stem)*cap off-stem subtrees. In particular no
conditional fresh-forest hypothesis is made about a path selected after
seeing future descendant data. -/
namespace KiwiLean.S0012
open Set MeasureTheory
open scoped Classical
noncomputable section

def sideRoots (B : ℕ) : Address → Finset Address
  | [] => ∅
  | i::w => ((Finset.range B).erase i).image (fun j => [j]) ∪ (sideRoots B w).image (List.cons i)

theorem sideRoots_card (B : ℕ) (v : Address) : (sideRoots B v).card ≤ v.length*B := by
  induction v with
  | nil => simp [sideRoots]
  | cons i w ih =>
    unfold sideRoots
    apply (Finset.card_union_le _ _).trans
    have h1 := (Finset.card_image_le (s := (Finset.range B).erase i) (f := fun j => [j])).trans (Finset.card_le_card (Finset.erase_subset _ _))
    have h2 := (Finset.card_image_le (s := sideRoots B w) (f := List.cons i)).trans ih
    simp only [Finset.card_range] at h1
    simpa [Nat.succ_mul,add_comm] using Nat.add_le_add h1 h2

def nearMarker (D L : ℕ) (T : Tree) := ∃ v : Address, v.length≤L ∧ Legal T v ∧ T v=D

theorem way_end {B D : ℕ} {T : Tree} {w : Address} (h : way B D T w) : T w=D := by
  induction w generalizing T with
  | nil => exact h
  | cons i w ih => exact ih h.2.2

theorem sides_lift (B i : ℕ) {w a : Address} (h : a ∈ sideRoots B w) : i::a ∈ sideRoots B (i::w) := by
  apply Finset.mem_union.mpr; right; exact Finset.mem_image.mpr ⟨a,h,rfl⟩

/-- The sought higher marker is genuine and still within the original
higher-rank lookahead after divergence; no exploration cutoff is imposed
on this (upper-bounding) side subtree. -/
theorem higher_way_diverges {B D A E : ℕ} (hcap : B<E) (hbar : A<D) (hdeg : D≠E)
    {T : Tree} {w z : Address} (hw : way B D T w) (hz : way A E T z) :
    ∃ a∈sideRoots B w, nearMarker E z.length (below T a) := by
  induction w generalizing T z with
  | nil =>
    change T []=D at hw
    cases z with
    | nil => exact False.elim (hdeg (hw.symm.trans hz))
    | cons j u => exact False.elim ((Nat.not_le_of_lt hbar) (hw ▸ hz.2.1))
  | cons i w ih =>
    cases z with
    | nil =>
      change T []=E at hz
      exact False.elim ((Nat.not_le_of_lt hcap) (hz ▸ hw.2.1))
    | cons j z =>
      by_cases he : j=i
      · subst j
        obtain ⟨a,ha,u,hL,hlegal,hD⟩ := ih hw.2.2 hz.2.2
        exact ⟨i::a,sides_lift B i ha,u,hL.trans (by simp),by simpa using hlegal,by simpa using hD⟩
      · refine ⟨[j],Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨he,Finset.mem_range.mpr (hz.1.trans_le hw.2.1)⟩,rfl⟩)),z,by simp,way_legal hz.2.2,way_end hz.2.2⟩

theorem Schedule.censored_route_of_sides_clean (s : Schedule) (n : ℕ)
    (hc : ∀ j, n<j → j<s.far n → s.cap n < s.marker j ∧ s.cap j < s.marker n ∧ s.marker n ≠ s.marker j)
    {T : Tree} {w : Address} (hw : way (s.cap n) (s.marker n) T w)
    (hside : ∀ a∈sideRoots (s.cap n) w, ∀ j, n<j → j<s.far n → ¬ nearMarker (s.marker j) (s.depth j) (below T a)) :
    s.route (fun Y => s.CensoredOK Y n) n T w := by
  induction w generalizing T with
  | nil => exact hw
  | cons i w ih =>
    refine ⟨hw.1,hw.2.1,?_,ih hw.2.2 ?_⟩
    · intro j hj hfar hvis
      obtain ⟨z,hL,hz⟩:=hvis
      obtain ⟨ha,hb,hd⟩:=hc j hj hfar
      obtain ⟨a,ha,u,hu,hl,hD⟩:=higher_way_diverges ha hb hd hw hz
      exact hside a ha j hj hfar ⟨u,hu.trans hL,hl,hD⟩
    · intro a ha j hj hfar
      simpa using hside (i::a) (sides_lift _ _ ha) j hj hfar

#print axioms higher_way_diverges
#print axioms Schedule.censored_route_of_sides_clean
end
end KiwiLean.S0012
