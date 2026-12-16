import KiwiLean.R398.PeelCutBox

/-!
# Escaping a disk-coordinate bank forces one predetermined box arm

This is a deterministic statement for every subset T of sites,
simultaneously. It therefore applies to either color, before any
conditioning, with a single arm event independent of the chosen path.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

open Crosscut

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

theorem box_escape (b : ℂ) (unit : ‖b‖ = 1) (h : ℝ) (hp : 0 < h) (hs : h ≤ 1)
    (K : ℕ) (kp : 1 ≤ K) :
    let z := D.map (anchor b h K)
    let d := clearance V z
    20000*(K:ℝ) ≤ d → ∃ q : Site, ∃ a b' : ℕ, 20 ≤ a ∧ K*a ≤ b' ∧
      ∀ (T : Set Site) (x y : Site),
      Walk (T ∩ V ∩ {s | dist (center s) z ≤ 7*d}) x y →
      dist (center x) z ≤ d/40 → h/6 ≤ dist (D.project (center y)) b →
        ∃ s ∈ boxAround q a, ∃ t ∉ boxAround q b', Walk T s t := by
  intro z d big
  have one : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  have large : 20000 ≤ d := by linarith only [big,one]
  obtain ⟨l,hl,Q,cut⟩ := D.anchor_cut unit hp hs kp (show z = _ from rfl) (show d = _ from rfl)
  obtain ⟨q,hq⟩ := site_near Q
  obtain ⟨a,b',twenty,ratio,inner,outer⟩ := scales kp big
  refine ⟨q,a,b',twenty,ratio,?_⟩
  intro T x y path close far
  let f := fun w => dist (D.project w) b
  have cont : ContinuousOn f (tileRegion V) := by
    simp only [f,dist_eq_norm]
    exact (D.back.1.continuousOn.sub continuousOn_const).norm
  have start : f (center x) < l := by
    have le : dist (center x) z ≤ d/2 := by linarith only [close,large]
    exact (D.anchor_half unit hp hs K le).trans hl.1
  have last : l ≤ f (center y) := by
    unfold f
    linarith only [hl.2,far,hp]
  obtain ⟨s,hs,route,w,hw,eq,hit⟩ := walk_sweep (fun _ m => m.1.2) path cont start last
  have near : dist w (center s) ≤ 1 := tile_bound hit
  have sw : dist (center s) z ≤ 7*d := hs.2
  have wz : dist w z ≤ 8*d := (dist_triangle w (center s) z).trans
    (by linarith only [near,sw,large])
  obtain ⟨sep,tiny⟩ := cut w hw eq wz
  have cs : dist (center s) (center q) ≤ tolerance K*d + 2 := by
    rw [dist_comm w (center s)] at near
    rw [dist_comm (center q) Q] at hq
    linarith only [near,tiny,hq,dist_triangle (center s) w Q,
      dist_triangle (center s) Q (center q)]
  refine ⟨s,to_box (by linarith only [cs,inner]),x,?_,
    route.symm.mono (fun _ m => m.1.1)⟩
  intro mem
  have small := from_box mem
  rw [dist_comm (center q) Q] at hq
  rw [dist_comm (center x) (center q)] at small
  linarith only [small,outer,sep,large,hq,close,dist_triangle Q (center q) (center x),
    dist_triangle Q (center x) z]

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
