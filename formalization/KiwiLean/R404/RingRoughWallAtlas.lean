import KiwiLean.R404.RingRoughWallShoulder

/-! A bounded-gap atlas query has a growing common portion of its
original terminals. This treats ordinary pixel contacts and one-step
contacts with the central square separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k i : ℕ}

theorem clear_square (clear : atlasClean k i) (T : Palette k) (K M : ℕ) :
    ∀ᶠ n in atTop, let r := ⌊panelStep i*meshRadius n⌋₊
      M ≤ r ∧ ∀ x : Site, latticeDist 0 x ≤ r+K+M+1 →
        ∀ j, ∀ w ∈ atlasPanel T (meshRadius n) j, latticeDist x w ≤ K →
          ∀ t : Fin M, ((r:ℤ)+1,(t.val:ℤ)) ∈ atlasPanel T (meshRadius n) j := by
  filter_upwards [wider_clean clear (K+K+M+1),
    (tendsto_nat_floor_atTop.comp (mesh_big.const_mul_atTop (panel_step_pos i))).eventually
      (eventually_ge_atTop M)] with n clean size
  refine ⟨size,fun x hx j w hw close t => ?_⟩
  apply clean T j w _ _ _ hw
  · have := latticeDist_triangle 0 x w
    omega
  have d := (shoulder_line (r:=⌊panelStep i*meshRadius n⌋₊) size t).1
  omega

theorem near_panel (clear : atlasClean k i) (T : Palette k) (j : Option Bool)
    {p q : Tile} (hp : p ∈ (atlasProbe i T j).crop.P)
    (hq : q ∈ (atlasProbe i T j).crop.Q) (near : Near p q) :
    Common (atlasProbe i T j) := by
  obtain ⟨K,close⟩ := near
  intro M
  filter_upwards [close,clear_square clear T K M,clear_bands k K M] with n hit clean bands
  obtain ⟨x,hx,y,hy,small⟩ := hit
  obtain ⟨xp,xd⟩ := cropped hp n hx
  have yq := (cropped hq n hy).1
  let r := ⌊panelStep i*meshRadius n⌋₊
  let U := atlasPanel T (meshRadius n)
  have size : M ≤ r := clean.1
  have self : latticeDist x x ≤ K := by simp [latticeDist_self]
  simp only [atlasProbe,sites_remove,sites_box,sites_colors] at xd
  change x ∈ U 0 \ boxAround 0 r at xd
  have shoulder (l : Fin 3) (a : x ∈ U l) (b : y ∈ shore (boxAround 0 r)) :
      Abundant (((U 0 \ boxAround 0 r) ∩ U l) ∩ shore (boxAround 0 r)) M := by
    obtain ⟨w,hw,adj⟩ := b
    have d := (latticeDist_triangle 0 w y).trans
      (Nat.add_le_add (show latticeDist _ _ ≤ r from hw)
        (adjacent_latticeDist_le_one (adjacent_symm adj)))
    have e := (latticeDist_triangle 0 y x).trans
      (Nat.add_le_add d ((latticeDist_comm _ _).trans_le small))
    have cover := clean.2 x (by omega)
    apply long_piece ((r:ℤ)+1) 0
    intro t
    rw [zero_add]
    exact ⟨⟨⟨cover 0 x xd.1 self t,(shoulder_line size t).2.1⟩,cover l x a self t⟩,
      (shoulder_line size t).2.2⟩
  rcases j with _|(_|_) <;>
    simp only [atlasProbe,sites_remove,sites_box,sites_near,sites_colors] at xp yq ⊢
  · by_cases far : r+K+M+1 < latticeDist 0 x
    · apply clear_cluster bands T r (x:=x) (by omega)
      intro l
      fin_cases l
      · exact ⟨x,xd.1,self⟩
      · exact ⟨x,xp,self⟩
      exact ⟨y,yq,small⟩
    have cover := clean.2 x (le_of_not_gt far)
    apply long_piece ((r:ℤ)+1) 0
    intro t
    rw [zero_add]
    exact ⟨⟨⟨cover 0 x xd.1 self t,(shoulder_line size t).2.1⟩,cover 1 x xp self t⟩,
      cover 2 y yq small t⟩
  · exact shoulder 1 xp yq
  exact shoulder 2 xp yq

#print axioms near_panel
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
