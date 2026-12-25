import KiwiLean.R404.RingClosedBankTiles
import KiwiLean.R404.RingFourArcCircle
import KiwiLean.R404.RingPhysicalHexAlternative
import KiwiLean.R398.PeelBoundaryCircle
/-! # The finite physical two-color alternative with four literal marked arcs -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.RingTransfer KiwiLean.R404.SquareDuality
open scoped unitInterval
def physicalFill {V : Set Site} (D : Pointed V) (a b c : ℝ) (u : board) :=
  D.map (D.d * circlePatch a b c (u.1.1,u.2.1))
theorem fill_disk {V : Set Site} (D : Pointed V) (a b c : ℝ) (p : ℝ×ℝ) :
    D.d * circlePatch a b c p ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff,norm_mul,D.unit,one_mul]
  exact clipDisk_bound _
theorem fill_continuous {V : Set Site} (D : Pointed V) (a b c : ℝ) :
    Continuous (physicalFill D a b c) := by
  have h := D.regular.2
  rw [closure_ball _ one_ne_zero] at h
  have xy : Continuous (fun u : board => ((u.1.1:ℝ),(u.2.1:ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  apply continuousOn_univ.mp
  exact h.comp (((circlePatch_cont a b c).comp xy).const_mul D.d).continuousOn
    (fun u _ => D.fill_disk _ _ _ _)
theorem fill_inside {V : Set Site} (D : Pointed V) (a b c : ℝ) (u : board) :
    physicalFill D a b c u∈unionTiles V := by
  rw [← closure_tiles]
  exact D.toDiskMap.map_closure (D.fill_disk _ _ _ _)
theorem marked_arc_alternative {V : Set Site} (D : Pointed V) {a b c : ℝ} (ap : 0≤a) (ab : a≤b) (bc : b≤c)
    (ct : c≤2*π) (W : Set Site) :
    RimRead.across (W∩V) (D.arcTiles 0 a) (D.arcTiles b c) ∨
    RimRead.across (Wᶜ∩V) (D.arcTiles a b) (D.arcTiles c (2*π)) := by
  apply four_site_hex (D.fill_continuous a b c) (D.fill_inside a b c) _ _ _ _ W
  · intro u on x vx hit
    have ux : u.1.val=0 := congrArg Subtype.val (show u.1=(0:squareI) from on)
    have image : physicalFill D a b c u=D.edge (angMix u.2.val a 0) := by
      unfold physicalFill edge
      rw [ux,(circlePatch_edges a b c _).1]
    exact ⟨vx,_,angMix_mem_rev u.2.2.1 u.2.2.2 ap,image ▸ hit⟩
  · intro u on x vx hit
    have ux : u.1.val=1 := congrArg Subtype.val (show u.1=(1:squareI) from on)
    have image : physicalFill D a b c u=D.edge (angMix u.2.val b c) := by
      unfold physicalFill edge
      rw [ux,(circlePatch_edges a b c _).2.1]
    exact ⟨vx,_,angMix_mem u.2.2.1 u.2.2.2 bc,image ▸ hit⟩
  · intro u on x vx hit
    have uy : u.2.val=0 := congrArg Subtype.val (show u.2=(0:squareI) from on)
    have image : physicalFill D a b c u=D.edge (angMix u.1.val a b) := by
      unfold physicalFill edge
      rw [uy,(circlePatch_edges a b c _).2.2.1]
    exact ⟨vx,_,angMix_mem u.1.2.1 u.1.2.2 ab,image ▸ hit⟩
  · intro u on x vx hit
    have uy : u.2.val=1 := congrArg Subtype.val (show u.2=(1:squareI) from on)
    have image : physicalFill D a b c u=D.edge (angMix u.1.val (2*π) c) := by
      unfold physicalFill edge
      rw [uy,(circlePatch_edges a b c _).2.2.2]
    exact ⟨vx,_,angMix_mem_rev u.1.2.1 u.1.2.2 ct,image ▸ hit⟩
#print axioms marked_arc_alternative
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
