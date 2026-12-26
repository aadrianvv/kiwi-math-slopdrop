import KiwiLean.R404.DrivePanelGeometry

/-! An interior site is wired exactly when its open cluster
touches one of the four walls. The deterministic identity retains
the original site field for every possible terminal. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {n : ℕ} {x y : Site} {ω : Config}

theorem touches_wall (hx : x ∈ sites n) (hy : y ∉ sites n) (e : adjacent x y) :
    ∃ s : Side, x ∈ (wall n s).sites := by
  simp only [member,abs_le] at hx hy
  unfold adjacent at e
  simp only [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at e
  have eq : x.1 = (n:ℤ) ∨ x.1 = -(n:ℤ) ∨ x.2 = (n:ℤ) ∨ x.2 = -(n:ℤ) := by omega
  rcases eq with h|h|h|h
  · exact ⟨(true,true),h.ge,h.le,hx.2⟩
  · exact ⟨(true,false),h.ge,h.le,hx.2⟩
  · exact ⟨(false,true),hx.1.1,hx.1.2,h.ge,h.le⟩
  exact ⟨(false,false),hx.1.1,hx.1.2,h.ge,h.le⟩

theorem leaves_wall {s : Side} (m : x ∈ (wall n s).sites) :
    ∃ y ∉ sites n, adjacent x y := by
  rcases s with ⟨_|_,_|_⟩
  · refine ⟨(x.1,x.2-1),?_,?_⟩
    simp [wall,Rect.sites,member,abs_le] at m ⊢; omega
    simp [adjacent]
  · refine ⟨(x.1,x.2+1),?_,?_⟩
    simp [wall,Rect.sites,member,abs_le] at m ⊢; omega
    simp [adjacent]
  · refine ⟨(x.1-1,x.2),?_,?_⟩
    simp [wall,Rect.sites,member,abs_le] at m ⊢; omega
    simp [adjacent]
  refine ⟨(x.1+1,x.2),?_,?_⟩
  simp [wall,Rect.sites,member,abs_le] at m ⊢; omega
  simp [adjacent]

theorem reaches_wall (hx : x ∈ sites n) (w : x ∈ wired (sites n) ω) :
    ∃ s : Side, ∃ y ∈ (wall n s).sites, Walk (sites n ∩ openSites ω) x y := by
  obtain ⟨z,out,path⟩ := w
  obtain ⟨y,hy,walk,t,ht,e⟩ := walk_to_exit hx (walk_reverse path) out
  obtain ⟨s,m⟩ := touches_wall hy ht e
  exact ⟨s,y,m,walk.mono (V := sites n ∩ openSites ω) fun _ h => ⟨h.2,h.1.resolve_right (fun k => k h.2)⟩⟩

theorem wired_of_walk {s : Side} (m : y ∈ (wall n s).sites)
    (w : Walk (sites n ∩ openSites ω) x y) : x ∈ wired (sites n) ω := by
  obtain ⟨z,out,e⟩ := leaves_wall m
  exact wired_append (wired_step (wired_outside out ω) (adjacent_symm e) w.target_mem.2)
    ((walk_reverse w).mono fun _ h => Or.inl h.2)

#print axioms reaches_wall
#print axioms wired_of_walk

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
