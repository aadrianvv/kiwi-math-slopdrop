import KiwiLean.R404.QuadPrefixMean
import KiwiLean.R404.QuadCare

/-! Concrete joint prices under separated single-board
geometry on a range of heights and terminal cutoffs. The whole
family is tested on one critical field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

open KiwiLean.R404.GPSRoom.Signals

def window (w : ℕ) (b t u : ℤ) : Set Signal :=
  {E | ∃ h l r : ℤ, h ≤ u ∧ t ≤ l ∧ l ≤ h ∧ t ≤ r ∧ r ≤ h ∧ E = observe w b h l r}

variable {w : ℕ} {b t u : ℤ}

theorem included (lo : b < t) (hi : u ≤ 3*(w:ℤ)) : window w b t u ⊆ tests w b := by
  rintro _ ⟨h,l,r,a,c,d,e,f,rfl⟩
  exact ⟨_,_,_,a.trans hi,lo.trans_le c,d,lo.trans_le e,f,rfl⟩

theorem window_merge (low : -(3*(w:ℤ)) ≤ b) (hi : u ≤ 3*(w:ℤ)) {A C : Signal}
    (a : A ∈ window w b t u) (c : C ∈ window w b t u) :
    (fun n => A n ∩ C n) ∈ window w b t u := by
  obtain ⟨h,l,r,h1,bl,lh,br,rh,rfl⟩ := a
  obtain ⟨g,i,j,g1,bi,ig,bj,jg,rfl⟩ := c
  exact ⟨_,_,_,(min_le_left h g).trans h1,le_min bl bi,min_le_min lh ig,
    le_min br bj,min_le_min rh jg,funext (merge low (h1.trans hi) (g1.trans hi) l r i j)⟩

theorem positive (low : -(3*(w:ℤ)) ≤ b) (hi : u ≤ 3*(w:ℤ))
    (placed : ∀ h l r : ℤ, h ≤ u → t ≤ l → l ≤ h → t ≤ r → r ≤ h →
      Nonempty (Board (box w b h) (west w b l) (east w b r))) :
    PositivePrices (window w b t u) := by
  intro F sub
  by_cases ne : F.Nonempty
  · have mem : common F ∈ window w b t u := by
      induction F using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty ne).elim
      | @insert E F _ ih =>
        have first := sub E (Finset.mem_insert_self _ _)
        by_cases nz : F.Nonempty
        · rw [show common (insert E F) = fun n => E n ∩ common F n by ext;simp [common]]
          exact window_merge low hi first (ih (fun _ m => sub _ (Finset.mem_insert_of_mem m)) nz)
        rw [Finset.not_nonempty_iff_eq_empty.mp nz,show common (insert E ∅) = E by ext;simp [common]]
        exact first
    obtain ⟨h,l,r,a,c,d,e,f,eq⟩ := mem
    obtain ⟨board⟩ := placed _ _ _ a c d e f
    obtain ⟨_,_,lim⟩ := board.price
    rw [eq]
    exact ⟨_,lim⟩
  have eq (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [eq]
  exact ⟨_,tendsto_const_nhds⟩

#print axioms positive

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
