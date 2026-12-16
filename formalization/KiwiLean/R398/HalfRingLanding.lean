import KiwiLean.R398.HalfRingEuclidean
import KiwiLean.R398.HalfRingBoxArm
import KiwiLean.R398.PeelCutEscape

/-! A physical anchor can be confined to a narrow part of the actual
boundary. The only paths that can leave that part before touching
the boundary trigger a single, predetermined square arm event. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Metric MeasureTheory
open Transform.Stop.Peel
open scoped ENNReal Classical
noncomputable section

def anchorPatch (V : Set Site) (z : ℂ) (d : ℝ) (P : ℂ → ℂ) (b : ℂ) (h : ℝ) : Set Site :=
  V ∩ {x : Site | dist (center x) z < 7*d ∧ dist (P (center x)) b < h/6}

/-- The boundary hit is the midpoint of a genuine exposed edge, not
an arbitrary complex point inferred from a near-boundary site. -/
def LandedAnchor (V : Set Site) (c : Site) (z : ℂ) (d : ℝ)
    (P : ℂ → ℂ) (b : ℂ) (h : ℝ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds c ∧
    (∀ x ∈ C.vertices, 38*anchorScale d < latticeDist c x ∧
      latticeDist c x ≤ 40*anchorScale d ∧ x ∈ openSites ω ∩ anchorPatch V z d P b h) ∧
    ∃ a ∈ C.vertices, ∃ x y : Site, Exposed V x y ∧
      dist (P (middle x y)) b < h/4 ∧ Walk (openSites ω ∩ anchorPatch V z d P b h) a x}

theorem landedAnchor_local (V : Set Site) (c : Site) (z : ℂ) (d : ℝ)
    (P : ℂ → ℂ) (b : ℂ) (h : ℝ) :
    SiteLocal (anchorPatch V z d P b h) (LandedAnchor V c z d P b h) := by
  intro ω ν he
  have tr {ω' ν' : Config} (eq : ∀ x ∈ anchorPatch V z d P b h, ω' x=ν' x) :
      ω' ∈ LandedAnchor V c z d P b h → ν' ∈ LandedAnchor V c z d P b h := by
    rintro ⟨C,hC,hV,a,ha,x,y,adj,mark,w⟩
    have m : openSites ω' ∩ anchorPatch V z d P b h ⊆ openSites ν' ∩ anchorPatch V z d P b h :=
      fun x hx => ⟨(eq x hx.2).symm.trans hx.1,hx.2⟩
    exact ⟨C,hC,fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,m (hV x hx).2.2⟩,
      a,ha,x,y,adj,mark,w.mono m⟩
  exact ⟨tr he,tr (fun x hx => (he x hx).symm)⟩

theorem landedAnchor_upper (V : Set Site) (c : Site) (z : ℂ) (d : ℝ)
    (P : ℂ → ℂ) (b : ℂ) (h : ℝ) : IsUpperSet (LandedAnchor V c z d P b h) := by
  rintro ω ν ord ⟨C,hC,hV,a,ha,x,y,adj,mark,w⟩
  have m := inter_subset_inter_left (anchorPatch V z d P b h) (openSites_subset_of_le ord)
  exact ⟨C,hC,fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,m (hV x hx).2.2⟩,
    a,ha,x,y,adj,mark,w.mono m⟩

/-- All inputs are geometric: clearance, mesh across a half-edge,
and the fixed exit after any path leaves the chart neighborhood. -/
structure AnchorScene (V : Set Site) (c : Site) (z : ℂ) (d : ℝ)
    (P : ℂ → ℂ) (b : ℂ) (h : ℝ) (K : ℕ) : Prop where
  ground : AnchorGround V c z d
  midpoint : ∀ {x y : Site}, Exposed V x y →
    dist (P (middle x y)) (P (center x)) ≤ h/12
  escape : ∃ q : Site, ∃ a b' : ℕ, 20 ≤ a ∧ K*a ≤ b' ∧
    ∀ (T : Set Site) (x y : Site),
      Walk (T ∩ V ∩ {s | dist (center s) z ≤ 7*d}) x y →
      dist (center x) z ≤ d/40 → h/6 ≤ dist (P (center y)) b →
        ∃ s ∈ boxAround q a, ∃ t ∉ boxAround q b', Walk T s t

theorem AnchorScene.of_diskMap {V : Set Site} (D : DiskMap V) {b : ℂ}
    (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1) {K : ℕ} (kp : 1 ≤ K)
    (mesh : D.Mesh (h/12)) :
    let z := D.map (Crosscut.anchor b h K)
    let d := clearance V z
    ∀ {c : Site}, dist (center c) z ≤ 1 → 20000*(K:ℝ) ≤ d →
      AnchorScene V c z d D.project b h K := by
  intro z d c near big
  obtain ⟨i,hi,inside,out⟩ := D.ground (show d = clearance V z from rfl)
  have kp' : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  refine ⟨⟨by linarith only [big,kp'],near,inside,out⟩,?_ ,D.box_escape b unit h hp hs K kp big⟩
  intro x y e
  exact mesh x e.inside _ (middle_tile e.adj) _ (center_tile x)

private theorem truncate_anchor {V : Set Site} {c q : Site} {z : ℂ} {d : ℝ}
    {P : ℂ → ℂ} {b : ℂ} {h : ℝ} {a b' : ℕ} (large : 20000 ≤ d)
    (midpoint : ∀ {x y : Site}, Exposed V x y →
      dist (P (middle x y)) (P (center x)) ≤ h/12)
    (escape : ∀ (T : Set Site) (x y : Site),
      Walk (T ∩ V ∩ {s | dist (center s) z ≤ 7*d}) x y →
      dist (center x) z ≤ d/40 → h/6 ≤ dist (P (center y)) b →
        ∃ s ∈ boxAround q a, ∃ t ∉ boxAround q b', Walk T s t) :
    AnchorGround.euclideanAnchor V c z d ⊆ LandedAnchor V c z d P b h ∪ BoxArm q a b' := by
  intro ω Ho
  by_cases bad : ω ∈ BoxArm q a b'
  · exact Or.inr bad
  · left
    obtain ⟨C,hC,hCore,marks,o,ho,x,hx,y,hy,adj,hphys,w⟩ := Ho
    let U : Set Site := openSites ω ∩ (V ∩ {s : Site | dist (center s) z < 7*d})
    have weak : U ⊆ openSites ω ∩ V ∩ {s : Site | dist (center s) z ≤ 7*d} := by
      intro s hs
      refine ⟨⟨hs.1,hs.2.1⟩,?_⟩
      change dist (center s) z ≤ 7*d
      exact (show dist (center s) z < 7*d from hs.2.2).le
    have allNear {a t : Site} (p : Walk U a t) (ha : dist (center a) z ≤ d/40) :
        dist (P (center t)) b < h/6 :=
      lt_of_not_ge fun far => bad (escape (openSites ω) a t (p.mono weak) ha far)
    have circle (s : Site) (hs : s ∈ C.vertices) :
        38*anchorScale d < latticeDist c s ∧ latticeDist c s ≤ 40*anchorScale d ∧
          s ∈ openSites ω ∩ anchorPatch V z d P b h := by
      obtain ⟨lo,hi,hv,hd,op⟩ := marks s hs
      have loc : dist (center s) z < 7*d := by linarith only [hd,large]
      exact ⟨lo,hi,op,hv,loc,allNear (Walk.refl ⟨op,hv,loc⟩) hd.le⟩
    have hn (t : Site) (p : Walk U o t) : t ∈ anchorPatch V z d P b h :=
      ⟨p.target_mem.2.1,p.target_mem.2.2,allNear p (marks o ho).2.2.2.1.le⟩
    let e : Exposed V x y := ⟨hx,hy,adj⟩
    have m := dist_triangle (P (middle x y)) (P (center x)) b
    have close : dist (P (middle x y)) b < h/4 := by
      linarith only [m,midpoint e,(hn x w).2.2]
    have route : Walk (U ∩ anchorPatch V z d P b h) o x := w.restrict_of_component hn
    have sub : U ∩ anchorPatch V z d P b h ⊆ openSites ω ∩ anchorPatch V z d P b h :=
      fun _ hs => ⟨hs.1.1,hs.2⟩
    exact ⟨C,hC,circle,o,ho,x,y,e,close,route.mono sub⟩

theorem AnchorScene.lower {V : Set Site} {c : Site} {z : ℂ} {d : ℝ} {P : ℂ → ℂ}
    {b : ℂ} {h : ℝ} {K : ℕ} (G : AnchorScene V c z d P b h K)
    (dom : Domain V) {p : ℝ} (rs : StripRSW p)
    (rare : ∀ q a b', 20 ≤ a → K*a ≤ b' → (siteLaw critical).real (BoxArm q a b') ≤ p^9/2) :
    p^9/2 ≤ (siteLaw critical).real (LandedAnchor V c z d P b h) := by
  obtain ⟨q,a,b',ha,hb,exit⟩ := G.escape
  have var := G.ground.anchor_lower rs dom
  have u := measureReal_mono (μ := siteLaw critical) (truncate_anchor G.ground.large G.midpoint exit)
  have j := measureReal_union_le (μ := siteLaw critical)
    (LandedAnchor V c z d P b h) (BoxArm q a b')
  linarith only [var,u,j,rare q a b' ha hb]

theorem exists_landing_parameters :
    ∃ (p : ℝ) (K : ℕ), StripRSW p ∧ 1 ≤ K ∧
      ∀ {V : Set Site} {c : Site} {z : ℂ} {d : ℝ} {P : ℂ → ℂ} {b : ℂ} {h : ℝ},
        Domain V → AnchorScene V c z d P b h K →
        p^9/2 ≤ (siteLaw critical).real (LandedAnchor V c z d P b h) := by
  obtain ⟨p,rs⟩ := critical_stripRSW
  obtain ⟨K,kp,rare⟩ := critical_boxArm_small (p^9/2) (by positivity [rs.pos])
  exact ⟨p,K,rs,kp,fun dom G => G.lower dom rs rare⟩

#print axioms exists_landing_parameters
#print axioms AnchorScene.of_diskMap

end
end KiwiLean.R398.Arm

