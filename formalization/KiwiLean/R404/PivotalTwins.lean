import KiwiLean.R404.PivotalLeg

/-! # Two mutually isolated tracks

Short legs on opposite axes cannot touch. Once one track has
entered the channel, its positive half-plane margin also rules
out all adjacencies to the opposite leg. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def isolated (T U : Set Site) : Prop :=
  ∀ x ∈ T, ∀ y ∈ U, x ≠ y ∧ ¬adjacent x y

variable {V : Set Site} {D : DiskMap V} {d b c : ℂ} {h M : ℝ} {v : Site}

theorem projected_step (mesh : D.Mesh (h/16)) {x y : Site} (hx : x ∈ V) (hy : y ∈ V)
    (e : adjacent x y) : dist (D.project (center x)) (D.project (center y)) ≤ h/8 := by
  refine (dist_triangle _ (D.project (middle x y)) _).trans ?_
  have t := mesh y hy _ (middle_tile (adjacent_symm e)) _ (center_tile y)
  rw [middle_swap y] at t
  linarith only [t,mesh x hx _ (center_tile x) _ (middle_tile e)]

theorem opposite_legs (vu : ‖center v‖ = 1) {n m : ℕ} (np : 1 ≤ n) (mp : 1 ≤ m) :
    ¬adjacent (n • v) (m • -v) := by
  intro adj
  have cmp := unit_distance adj
  rw [center_nsmul,center_nsmul,center_neg,smul_neg,dist_eq_norm,sub_neg_eq_add,← add_smul,
    norm_smul,vu,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at cmp
  linarith only [cmp,show (1:ℝ) ≤ n by exact_mod_cast np,show (1:ℝ) ≤ m by exact_mod_cast mp]

theorem tracks_isolated (du : ‖d‖ = 1) (vu : ‖center v‖ = 1)
    (hp : 0 < h) (mesh : D.Mesh (h/16)) :
    isolated (track D d b h M v) (track D (-d) c h M (-v)) := by
  rintro x ⟨hx,_,px,cx,_⟩ y ⟨hy,_,py,cy,_⟩
  rw [along_neg] at py cy
  constructor
  · intro eq
    rw [eq] at px
    linarith only [px,py]
  intro adj
  have cmp := along_dist du (D.project (center x)) (D.project (center y))
  have s := projected_step mesh hx hy adj
  rcases cx with l|⟨n,np,rfl⟩
  · linarith only [cmp,s,l,py,hp]
  rcases cy with r|⟨m,mp,rfl⟩
  · linarith only [cmp,s,r,px,hp]
  exact opposite_legs vu np mp adj

structure Access (D : DiskMap V) (b : ℂ) (h M : ℝ) (T : Set Site) : Prop where
  inside : T ⊆ V
  bound : ∀ i ∈ T, ‖center i‖ ≤ 2*accessBound M h+1
  contacts : ∀ i ∈ T, ∀ j, Exposed V i j → dist (D.project (middle i j)) b ≤ 2*h
  path : ∃ v i j : Site, adjacent 0 v ∧ Exposed V i j ∧ Walk T v i

theorem access_track (du : ‖d‖ = 1) (bu : ‖b‖ = 1)
    (adj : adjacent 0 v) (vu : ‖center v‖ = 1)
    (direction : 1/4 ≤ along d (center v)) (top : radius V ≤ M)
    (large : 2 ≤ legRatio * radius V) (hp : 0 < h) (hs : h ≤ legRatio/16)
    (mesh : D.Mesh (h/16)) (face : 2*h ≤ along d b) :
    Access D b h M (track D d b h M v) := by
  obtain ⟨i,j,e,path⟩ := single_track du bu adj vu direction top large hp hs mesh face
  exact ⟨fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2.2.2,⟨v,i,j,adj,e,path⟩⟩

theorem twin_tracks (bu : ‖b‖ = 1) (cu : ‖c‖ = 1) (top : radius V ≤ M)
    (large : 2 ≤ legRatio * radius V) (hp : 0 < h) (hs : h ≤ legRatio/16)
    (mesh : D.Mesh (h/16)) (gap : 4*h ≤ dist b c) :
    ∃ T U, Access D b h M T ∧ Access D c h M U ∧ isolated T U := by
  obtain ⟨d,du,f,g⟩ := dividing_axis bu cu (by linarith only [hp,gap])
  obtain ⟨v,adj,vu,dir⟩ := pick_axis du
  have adj' : adjacent 0 (-v) := by
    simpa only [neg_add_cancel,add_zero] using
      (adjacent_add_left_iff (-v) v 0).mpr (adjacent_symm adj)
  refine ⟨_,_,access_track du bu adj vu dir top large hp hs mesh (by linarith only [f,gap]),
    access_track (by rw [norm_neg,du]) cu adj' (by rw [center_neg,norm_neg,vu]) ?_
      top large hp hs mesh (by linarith only [g,gap]),tracks_isolated du vu hp mesh⟩
  rwa [center_neg,along_neg,along_neg',neg_neg]

#print axioms twin_tracks
end KiwiLean.R404.Triangular.PivotalAngle
