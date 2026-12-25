import KiwiLean.R404.RingRoughAttachment
import KiwiLean.R404.RingRimWander

/-! A deletion near the rim can be used as an artificial dark site only
where there are two disjoint long bright arms. Outside the three-arm event
every dark excursion from any such site stays close to a two-arm mark.
The number of returns to the deleted set is unrestricted. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open KiwiLean.R404.RingTransfer

def brightFork {V : Set Site} (D : Pointed V) (h b : ℝ) (ω : Config) (t : ℝ) : Prop :=
  let A := arm V (D.tipDist t) h b
  ω ∈ disjointColorOccurrence A A

def forkZone {V : Set Site} (D : Pointed V) (h b : ℝ) (ω : Config) : Set Site :=
  {z | z ∈ V ∧ ∃ t, D.tipDist t z ≤ h ∧ D.brightFork h b ω t}

def forkShadow {V : Set Site} (D : Pointed V) (h b : ℝ) (ω : Config) : Set Site :=
  (openSites (flipColors ω) ∩ V) ∪ D.forkZone h b ω

theorem forkShadow_sub {V : Set Site} (D : Pointed V) (h b : ℝ) (ω : Config) :
    D.forkShadow h b ω ⊆ V := union_subset inter_subset_right (fun _ hz => hz.1)

theorem fork_mark_near {V : Set Site} (D : Pointed V) {h b r d : ℝ} {ω : Config}
    (fine : h+2*(tileConstant*(radius V)^(-holder)) ≤ r)
    (hr : h ≤ r) (hd : h ≤ d) (db : d ≤ b)
    (safe : ω ∉ D.tripleRim r d) {x y : Site} (base : x ∈ D.forkZone h b ω)
    (path : Walk (D.forkShadow h b ω) x y) :
    ∃ t, D.tipDist t y ≤ d ∧ D.brightFork h b ω t := by
  by_cases member : y ∈ D.forkZone h b ω
  · obtain ⟨_,t,near,fork⟩ := member
    exact ⟨t,near.trans hd,fork⟩
  rcases path.symm.stay_or_first_exit (D:=(D.forkZone h b ω)ᶜ) member with
    stay | ⟨i,j,track,step,_,hit⟩
  · exact ((Walk.target_mem stay).2 base).elim
  obtain ⟨vj,t,near,fork⟩ := (show j ∈ D.forkZone h b ω from not_not.mp hit)
  refine ⟨t,?_,fork⟩
  by_contra! far
  have dark : Walk (openSites (flipColors ω) ∩ V) i y :=
    track.symm.mono (fun _ hz => hz.1.resolve_right hz.2)
  have pay := (abs_le.mp (D.tipDist_mesh t j vj i dark.1.2 (adjacent_symm step))).2
  unfold localError at pay
  have close : D.tipDist t i ≤ r := by linarith only [pay,near,fine]
  have sub : arm V (D.tipDist t) h b ⊆ arm V (D.tipDist t) r d := by
    rintro ν ⟨a,c,ha,hc,p⟩
    exact ⟨a,c,ha.trans hr,db.trans hc,p⟩
  exact safe ⟨t,Or.inl (Or.inl ⟨disjointColorOccurrence_mono sub sub fork,
    ⟨i,y,close,far.le,dark⟩⟩)⟩

theorem fork_shadow_collar {V : Set Site} (D : Pointed V) {h b r d : ℝ} {ω : Config}
    (fine : h+2*(tileConstant*(radius V)^(-holder)) ≤ r)
    (hr : h ≤ r) (hd : h ≤ d) (db : d ≤ b)
    (safe : ω ∉ D.tripleRim r d) {x y : Site} (base : x ∈ D.forkZone h b ω)
    (path : Walk (D.forkShadow h b ω) x y) :
    1-d ≤ ‖D.relative (center y)‖ := by
  obtain ⟨t,near,_⟩ := D.fork_mark_near fine hr hd db safe base path
  have bound := abs_norm_sub_norm_le (D.relative (center y)) (direction t)
  rw [← dist_eq_norm,Boundary.unit] at bound
  linarith only [(abs_le.mp (bound.trans near)).1]

theorem fork_near_sentinel {V : Set Site} (D : Pointed V) {h b d k t s : ℝ} {ω : Config}
    (fork : D.brightFork h b ω t) (hd : h ≤ d) (pay : 2*d ≤ k) (kb : 2*k ≤ b)
    (move : dist (direction t) (direction s) ≤ k) :
    ω ∈ arm V (D.tipDist s) (2*k) (b/2) := by
  obtain ⟨_,_,_,one,_⟩ := fork
  obtain ⟨x,y,hx,hy,path⟩ := one (b:=ω) (fun _ _ => rfl)
  have low : D.tipDist s x ≤ D.tipDist t x+k :=
    (dist_triangle _ (direction t) _).trans (add_le_add le_rfl move)
  have high : D.tipDist t y ≤ D.tipDist s y+k :=
    (dist_triangle _ (direction s) _).trans (add_le_add le_rfl (by rwa [dist_comm]))
  exact ⟨x,y,by linarith only [hx,low,hd,pay,dist_nonneg.trans move],
    by linarith only [hy,high,kb],path⟩

#print axioms fork_shadow_collar
#print axioms fork_near_sentinel
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
