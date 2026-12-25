import KiwiLean.R404.RingRoughForkTransit
import KiwiLean.R404.RingWiredExterior

/-! Once the bright two-arm sites have been deleted, every simple transit
has a compact interior subpath between small neighbourhoods of its two
endpoints. Deep paint may be completely arbitrary. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.Pivotal KiwiLean.R404.Triangular.RimRead

theorem clip_between_ends {S A B K P Q : Set Site} {x y : Site}
    (path : Walk S x y) (left : x ∈ A) (right : y ∈ B)
    (apart : Disjoint A B) (noJump : ∀ i ∈ A, ∀ j ∈ B, ¬ adjacent i j)
    (core : ∀ i ∈ S, i ∉ A → i ∉ B → i ∈ K)
    (start : ∀ i ∈ S, ∀ j ∈ A, adjacent i j → i ∈ P)
    (stop : ∀ i ∈ S, ∀ j ∈ B, adjacent i j → i ∈ Q) :
    across (S ∩ K) P Q := by
  rcases path.stay_or_first_exit (D:=Bᶜ) (disjoint_left.mp apart left) with
    stay | ⟨i,j,pre,adj,_,jb⟩
  · exact ((Walk.target_mem stay).2 right).elim
  have bj : j ∈ B := not_not.mp jb
  have ia : i ∉ A := fun h => noJump i h j bj adj
  rcases pre.symm.stay_or_first_exit (D:=Aᶜ) ia with
    stay | ⟨u,v,track,edge,_,va⟩
  · exact ((Walk.target_mem stay).2 left).elim
  refine ⟨u,start u (Walk.target_mem track).1.1 v (not_not.mp va) edge,
    i,stop i (Walk.target_mem pre).1 j bj adj,track.symm.mono ?_⟩
  exact fun z hz => ⟨hz.1.1,core z hz.1.1 hz.2 hz.1.2⟩

def deepSites {V : Set Site} (D : Pointed V) (d : ℝ) : Set Site :=
  {z | ∀ t, d < D.tipDist t z}

def arcTube {V : Set Site} (D : Pointed V) (a c w : ℝ) : Set Site :=
  {z | ∃ t ∈ Icc a c, D.tipDist t z ≤ w}

theorem fork_free_crop {V W : Set Site} (D : Pointed V) {ω : Config} (same : D.rimAgreement W ω)
    {h b : ℝ} (hb : h ≤ b) (fine : 4*(tileConstant*(radius V)^(-holder)) ≤ h)
    (room : b+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4) {x y : Site}
    {a c l u : ℝ} (left : x ∈ D.arcTiles a c) (right : y ∈ D.arcTiles l u)
    (apart : 6*b < dist (D.relative (center x)) (D.relative (center y)))
    (path : Walk ((W \ D.forkZone h b ω) ∩ V) x y) :
    across ((W ∩ V) ∩ D.deepSites (h/2)) (D.arcTube a c (4*b)) (D.arcTube l u (4*b)) := by
  let Z := fun z => D.relative (center z)
  let e := tileConstant*(radius V)^(-holder)
  change 4*e ≤ h at fine
  have ep : 0 < e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)
  let A := {i | dist (Z i) (Z x) ≤ 2*b}
  let B := {i | dist (Z i) (Z y) ≤ 2*b}
  obtain ⟨p,simple,cov⟩ := exists_simple_walk path
  let S := {v | v ∈ p.support}
  have track : Walk S x y := by
    have q := walk_interval p (Nat.zero_le p.length) le_rfl
    rw [p.getVert_zero,p.getVert_length] at q
    exact q.mono (by rintro _ ⟨i,_,rfl⟩; exact p.getVert_mem_support i)
  have incl (v : Site) (used : v ∈ p.support) : v ∈ W ∩ V :=
    ⟨(cov _ used).1.1,(cov _ used).2⟩
  have sep {i j : Site} (ia : i ∈ A) (jb : j ∈ B) : 2*b < dist (Z i) (Z j) := by
    change dist (Z i) (Z x) ≤ 2*b at ia
    change dist (Z j) (Z y) ≤ 2*b at jb
    change 6*b < dist (Z x) (Z y) at apart
    rw [dist_comm] at ia
    linarith only [ia,jb,apart,dist_triangle (Z x) (Z i) (Z j),dist_triangle (Z x) (Z j) (Z y)]
  have cap {v i j : Site} {s t : ℝ} (endpt : v ∈ D.arcTiles s t) (is : i ∈ S)
      (js : j ∈ S) (near : dist (Z j) (Z v) ≤ 2*b) (edge : adjacent i j) :
      i ∈ D.arcTube s t (4*b) := by
    obtain ⟨vv,m,hm,hit⟩ := endpt
    have close : dist (Z v) (direction m) ≤ e := by
      unfold Z
      rw [← D.relative_edge m,D.relative_dist]
      exact D.toDiskMap.power_mesh v vv _ (center_tile _) _ hit
    have step : dist (Z i) (Z j) ≤ 2*e := D.chart_center_step (cov _ is).2 (cov _ js).2 edge
    refine ⟨m,hm,?_⟩
    change dist (Z i) (direction m) ≤ 4*b
    linarith only [near,close,step,fine,hb,ep,dist_triangle (Z i) (Z j) (Z v),
      dist_triangle (Z i) (Z v) (direction m)]
  have hit : across (S ∩ D.deepSites (h/2)) (D.arcTube a c (4*b)) (D.arcTube l u (4*b)) := by
    refine clip_between_ends (A:=A ∩ S) (B:=B ∩ S) track
      ⟨by change dist (Z x) (Z x) ≤ 2*b; rw [dist_self]; linarith,track.1⟩
      ⟨by change dist (Z y) (Z y) ≤ 2*b; rw [dist_self]; linarith,track.target_mem⟩ ?_ ?_ ?_
      (fun _ is _ js edge => cap left is js.2 js.1 edge)
      (fun _ is _ js edge => cap right is js.2 js.1 edge)
    · apply disjoint_left.mpr
      intro i ia ib
      have impossible := sep ia.1 ib.1
      rw [dist_self] at impossible
      linarith only [impossible,fine,hb,ep]
    · intro i ia j jb edge
      have step : dist (Z i) (Z j) ≤ 2*e := D.chart_center_step (cov _ ia.2).2 (cov _ jb.2).2 edge
      linarith only [step,sep ia.1 jb.1,fine,hb,ep]
    intro i is offa offb m
    by_contra! low
    have far (v : Site) (avoid : ¬ dist (Z i) (Z v) ≤ 2*b) : b < D.tipDist m v := by
      have tri := dist_triangle (Z i) (direction m) (Z v)
      rw [dist_comm (direction m)] at tri
      change dist (Z i) (direction m) ≤ h/2 at low
      change b < dist (Z v) (direction m)
      linarith only [tri,low,hb,not_le.mp avoid,fine,ep]
    exact (cov _ is).1.2 (D.transit_in_fork same hb room simple incl
      (far x (fun ha => offa ⟨ha,is⟩)) (far y (fun ha => offb ⟨ha,is⟩)) is
      (by change D.tipDist m i + 2*e ≤ h; linarith only [low,fine]))
  obtain ⟨i,hi,j,hj,q⟩ := hit
  exact ⟨i,hi,j,hj,q.mono (V:=(W ∩ V) ∩ D.deepSites (h/2)) (fun v hv => ⟨incl v hv.1,hv.2⟩)⟩

#print axioms fork_free_crop
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
