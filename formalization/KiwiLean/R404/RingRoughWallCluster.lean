import KiwiLean.R404.RingRoughWallBands

/-! Away from the central square, a bounded lattice gap between a
pair of bank pieces forces many common sites of the original banks.
The argument uses the individual domain pixel at the first contact. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k n K M : ℕ}

theorem lift_pixels (bands : ∀ p q : atlas k,
    Bands K M (pixelRect (meshRadius n) p.val) (pixelRect (meshRadius n) q.val))
    (p : Fin 3 → atlas k) (x : Site)
    (close : ∀ i, ∃ z ∈ (pixelRect (meshRadius n) (p i).val).sites, latticeDist x z ≤ K) :
    ∃ a b : ℤ, ∀ j : Fin M, latticeDist x (a,b+j.val) ≤ K+M ∧
      ∀ i, (a,b+j.val) ∈ (pixelRect (meshRadius n) (p i).val).sites := by
  let R (i) := pixelRect (meshRadius n) (p i).val
  have bounds (i) : (R i).xlo ≤ x.1+K ∧ x.1-K ≤ (R i).xhi ∧
      (R i).ylo ≤ x.2+K ∧ x.2-K ≤ (R i).yhi := by
    obtain ⟨z,hz,near⟩ := close i
    change z ∈ (R i).sites at hz
    simp only [Rect.sites,mem_ofPred_eq] at hz
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at near
    omega
  obtain ⟨a,al,ah,ab⟩ := interval_lift (K:=K) (M:=M) x.1
    (fun i => (R i).xlo) (fun i => (R i).xhi)
    (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i j => (bands (p i) (p j)).1)
  obtain ⟨b,bl,bh,bb⟩ := interval_lift (K:=K) (M:=M) x.2
    (fun i => (R i).ylo) (fun i => (R i).yhi)
    (fun i => (bounds i).2.2.1) (fun i => (bounds i).2.2.2) (fun i j => (bands (p i) (p j)).2)
  refine ⟨a,b,fun j => ⟨?_,?_⟩⟩
  · simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub];omega
  intro i
  change (R i).xlo ≤ a ∧ a ≤ (R i).xhi ∧ (R i).ylo ≤ b+j.val ∧ b+j.val ≤ (R i).yhi
  have := ab i;have := bb i;omega

theorem clear_cluster (bands : ∀ p q : atlas k,
    Bands K M (pixelRect (meshRadius n) p.val) (pixelRect (meshRadius n) q.val))
    (T : Palette k) (r : ℕ) {x : Site} (far : r+K+M < latticeDist 0 x)
    (close : ∀ i, ∃ z ∈ atlasPanel T (meshRadius n) i, latticeDist x z ≤ K) :
    Abundant (((atlasPanel T (meshRadius n) 0 \ boxAround 0 r) ∩
      atlasPanel T (meshRadius n) 1) ∩ atlasPanel T (meshRadius n) 2) M := by
  choose z hz near using close
  choose p hp mem using hz
  obtain ⟨a,b,all⟩ := lift_pixels bands p x
    (fun i => ⟨z i,(pixelRect_exact (mesh_pos n) (p i).val _).mp (mem i),near i⟩)
  apply long_piece a b
  intro j
  have yes (i) : (a,b+j.val) ∈ atlasPanel T (meshRadius n) i :=
    ⟨p i,hp i,(pixelRect_exact (mesh_pos n) (p i).val _).mpr ((all j).2 i)⟩
  refine ⟨⟨⟨yes 0,?_⟩,yes 1⟩,yes 2⟩
  intro bad
  have low := (latticeDist_triangle 0 (a,b+j.val) x).trans
    (Nat.add_le_add (show latticeDist _ _ ≤ r from bad)
      ((latticeDist_comm _ _).trans_le (all j).1))
  omega

#print axioms clear_cluster
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
