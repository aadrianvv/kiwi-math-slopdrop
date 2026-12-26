import KiwiLean.R404.RingRoughBankWalk

/-! Four axial rectangles give the exact cyclic interval on the square
rim. Keeping one endpoint open assigns each corner to a unique side,
including at mesh widths too small for a scale estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
open Nolin

def sides (r a b : ℕ → ℤ) : Banks :=
  {fun n => ⟨max (-r n) (a n-r n),min (r n) (b n-r n-1),-r n,-r n⟩,
   fun n => ⟨r n,r n,max (-r n+1) (a n-3*r n),min (r n) (b n-3*r n-1)⟩,
   fun n => ⟨max (-r n) (5*r n-b n+1),min (r n-1) (5*r n-a n),r n,r n⟩,
   fun n => ⟨-r n,-r n,max (-r n+1) (7*r n-b n+1),min (r n-1) (7*r n-a n)⟩}

theorem sites_sides (r : ℕ → ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    sites (sides (fun n => r n) a b) n =
      {x | latticeDist 0 x = r n ∧ a n ≤ rimKey (r n) x ∧ rimKey (r n) x < b n} := by
  ext x
  simp only [sites,sides,mem_ofPred_eq,Finset.exists_mem_insert,Finset.mem_singleton,
    exists_eq_left,Rect.sites,le_min_iff,max_le_iff,latticeDist,sub_zero,siteRadius,rimKey]
  split_ifs <;> omega

def sectionAt {l : ℕ} (r : ℕ → ℕ) (i : Fin (8*l)) : Banks :=
  sides (fun n => ↑(l*r n)) (fun n => (i.val:ℤ)*r n) (fun n => (i.val:ℤ)*r n + r n)

theorem sites_section {l : ℕ} (r : ℕ → ℕ) (i : Fin (8*l)) (n : ℕ) :
    sites (sectionAt r i) n = Rim.sector (r n) i :=
  sites_sides (fun n => l*r n) _ _ _

def whole (r : ℕ → ℕ) : Banks :=
  sides (fun n => r n) (fun _ => 0) (fun n => 8*(r n:ℤ)+1)

theorem sites_whole (r : ℕ → ℕ) (n : ℕ) : sites (whole r) n = Corridor.rim (r n) := by
  rw [whole,sites_sides r]
  ext x
  simp only [Corridor.rim,mem_ofPred_eq,latticeDist,sub_zero,siteRadius,rimKey]
  split_ifs <;> omega

#print axioms sites_section
#print axioms sites_whole
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
