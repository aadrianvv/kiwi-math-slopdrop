import KiwiLean.R398.HalfRingAnchor

/-! Euclidean buffers for the physical half-ring anchor. One may
take the circuit inside d/40 and the open walk and its true landing
midpoint inside 7d, retaining a whole d/200 inner disk. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory Metric
open scoped ENNReal Classical
noncomputable section

theorem center_dist_eq_radius_sub (c x : Site) :
    dist (center c) (center x) = euclideanRadius (x-c) := by
  rw [dist_comm,center_dist,dist_eq_norm]
  have H := equilateral_add c (x-c)
  rw [show c+(x-c)=x by abel] at H
  rw [euclideanRadius]
  congr 1
  rw [H]
  abel

theorem latticeRadius_le_three_halves_euclidean (x : Site) :
    (siteRadius x:ℝ) ≤ (3/2)*euclideanRadius x := by
  have hn : 0 ≤ euclideanRadius x := norm_nonneg _
  have hs := euclideanRadius_sq x
  have fst : |(x.1:ℝ)| ≤ (3/2)*euclideanRadius x := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ((x.1:ℝ)+2*(x.2:ℝ)),sq_nonneg (x.1:ℝ)]
  have snd : |(x.2:ℝ)| ≤ (3/2)*euclideanRadius x := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg ((x.2:ℝ)+2*(x.1:ℝ)),sq_nonneg (x.2:ℝ)]
  have cast (n : ℤ) : (n.natAbs:ℝ)=|(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  simpa only [siteRadius,Nat.cast_max,cast] using max_le fst snd

theorem latticeDist_le_centerDist (c x : Site) : (latticeDist c x : ℝ) ≤ (3/2)*dist (center c) (center x) := by
  rw [latticeDist,center_dist_eq_radius_sub]
  exact latticeRadius_le_three_halves_euclidean (x-c)

theorem centerDist_le_latticeDist (c x : Site) : dist (center c) (center x) ≤ 2*(latticeDist c x : ℝ) := by
  rw [latticeDist,center_dist_eq_radius_sub]
  exact euclideanRadius_le_lattice (x-c)

theorem adjacent_center_dist_one {x y : Site} (e : adjacent x y) : dist (center x) (center y) = 1 := by
  obtain ⟨d,h|h⟩ := adjacent_has_unit_orientation e
  · rw [center_dist_eq_radius_sub,show y-x=unitStep d by rw [h]; abel]
    exact euclideanRadius_unit d
  · rw [dist_comm,center_dist_eq_radius_sub,show x-y=unitStep d by rw [h]; abel]
    exact euclideanRadius_unit d

theorem midpoint_dist_left_of_adj {x y : Site} (e : adjacent x y) :
    dist ((center x+center y)/2) (center x) = 1/2 := by
  rw [dist_eq_norm,show (center x+center y)/2 - center x = (center y-center x)/2 by ring,norm_div]
  have D := adjacent_center_dist_one e
  rw [dist_comm,dist_eq_norm] at D
  rw [D]
  norm_num

def anchorScale (d : ℝ) : ℕ := ⌊d/4000⌋₊

theorem anchorScale_bounds {d : ℝ} (hd : 20000 ≤ d) :
    5 ≤ anchorScale d ∧ 4000*(anchorScale d:ℝ) ≤ d ∧ d < 4000*((anchorScale d:ℝ)+1) := by
  have hp : 0 ≤ d/4000 := by linarith
  have n₀ := Nat.floor_le hp
  have n₁ := Nat.lt_floor_add_one (d/4000)
  have n₂ : 5 ≤ anchorScale d := by
    unfold anchorScale
    apply Nat.le_floor
    norm_num
    linarith
  exact ⟨n₂,by dsimp [anchorScale]; linarith,by dsimp [anchorScale]; linarith⟩

/-- Elementary clearance at a single Koebe anchor, with the mesh
rounding stated explicitly. This contains no crossing probability. -/
structure AnchorGround (V : Set Site) (c : Site) (z : ℂ) (d : ℝ) : Prop where
  large : 20000 ≤ d
  near : dist (center c) z ≤ 1
  inside : ∀ x : Site, dist (center x) z ≤ d-2 → x ∈ V
  out : ∃ x ∉ V, dist (center x) z ≤ d+1

namespace AnchorGround

variable {V : Set Site} {c : Site} {z : ℂ} {d : ℝ}

theorem box_in (A : AnchorGround V c z d) : boxAround c (40*anchorScale d) ⊆ V := by
  intro x hx
  have h := (anchorScale_bounds A.large).2.1
  have l : latticeDist c x ≤ 40*anchorScale d := hx
  have lr : (latticeDist c x:ℝ) ≤ 40*(anchorScale d:ℝ) := by exact_mod_cast l
  have e := (dist_triangle (center x) (center c) z).trans (add_le_add
    ((dist_comm _ _).le.trans (centerDist_le_latticeDist c x)) A.near)
  exact A.inside x (by linarith [A.large])

theorem box_out (A : AnchorGround V c z d) : ∃ x ∈ boxAround c (11000*anchorScale d), x ∉ V := by
  obtain ⟨x,hx,h⟩ := A.out
  have hw := (dist_triangle (center c) z (center x)).trans
    (add_le_add A.near ((dist_comm _ _).le.trans h))
  have al := anchorScale_bounds A.large
  have sz : (5:ℝ) ≤ (anchorScale d:ℝ) := by exact_mod_cast al.1
  have hx' := (latticeDist_le_centerDist c x).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have lr : (latticeDist c x:ℝ) ≤ 11000*(anchorScale d:ℝ) := by linarith [al.2.2]
  exact ⟨x,by change latticeDist c x ≤ 11000*anchorScale d; exact_mod_cast lr,hx⟩

theorem small_core (A : AnchorGround V c z d) : {x : Site | dist (center x) z ≤ d/200} ⊆ boxAround c (38*anchorScale d) := by
  intro x hx
  have h : dist (center x) z ≤ d/200 := hx
  have e := (dist_triangle (center c) z (center x)).trans (add_le_add A.near ((dist_comm _ _).le.trans h))
  have al := anchorScale_bounds A.large
  have sz : (5:ℝ) ≤ (anchorScale d:ℝ) := by exact_mod_cast al.1
  have H := (latticeDist_le_centerDist c x).trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have lr : (latticeDist c x:ℝ) ≤ 38*(anchorScale d:ℝ) := by linarith [al.2.2]
  change latticeDist c x ≤ 38*anchorScale d
  exact_mod_cast lr

theorem cap_box (A : AnchorGround V c z d) : boxAround c (40*anchorScale d) ⊆ {x : Site | dist (center x) z < d/40} := by
  intro x hx
  have H : latticeDist c x ≤ 40*anchorScale d := hx
  have hr : (latticeDist c x:ℝ) ≤ 40*(anchorScale d:ℝ) := by exact_mod_cast H
  have e := (dist_triangle (center x) (center c) z).trans
    (add_le_add ((dist_comm _ _).le.trans (centerDist_le_latticeDist c x)) A.near)
  change dist (center x) z < d/40
  linarith [(anchorScale_bounds A.large).2.1,A.large]

theorem path_box (A : AnchorGround V c z d) {x : Site} (hx : x ∈ boxAround c (13000*anchorScale d)) :
    dist (center x) z ≤ 13*d/2+1 := by
  have h : latticeDist c x ≤ 13000*anchorScale d := hx
  have hr : (latticeDist c x:ℝ) ≤ 13000*(anchorScale d:ℝ) := by exact_mod_cast h
  have e := (dist_triangle (center x) (center c) z).trans
    (add_le_add ((dist_comm _ _).le.trans (centerDist_le_latticeDist c x)) A.near)
  linarith [(anchorScale_bounds A.large).2.1]

def euclideanAnchor (V : Set Site) (c : Site) (z : ℂ) (d : ℝ) : Set Config :=
  {ω | ∃ C : LatticeCycle, C.Surrounds c ∧
    {x : Site | dist (center x) z ≤ d/200} ⊆ C.inside c ∧
    (∀ x ∈ C.vertices, 38*anchorScale d < latticeDist c x ∧
      latticeDist c x ≤ 40*anchorScale d ∧ x ∈ V ∧ dist (center x) z < d/40 ∧ x ∈ openSites ω) ∧
    ∃ a ∈ C.vertices, ∃ x ∈ V, ∃ y ∉ V, adjacent x y ∧
      dist ((center x+center y)/2) z < 7*d ∧
      Walk (openSites ω ∩ (V ∩ {u : Site | dist (center u) z < 7*d})) a x}

theorem anchor_subset (A : AnchorGround V c z d) : physicalAnchor V c (anchorScale d) ⊆ euclideanAnchor V c z d := by
  rintro ω ⟨C,hC,hV,hOpen,a,ha,x,hx,y,hy,adj,p⟩
  have g := C.annular_inside_sandwich hC (fun u hu => (hOpen u hu).1) (fun u hu=> (hOpen u hu).2.1)
  have hit := (dist_triangle ((center x+center y)/2) (center x) z).trans
    (add_le_add (midpoint_dist_left_of_adj adj).le (A.path_box p.target_mem.2.2))
  refine ⟨C,hC,A.small_core.trans g.1,fun u hu => ⟨(hOpen u hu).1,(hOpen u hu).2.1,hV hu,A.cap_box (hOpen u hu).2.1,(hOpen u hu).2.2⟩,
    a,ha,x,hx,y,hy,adj,by linarith [A.large],p.mono ?_⟩
  intro v hv
  refine ⟨hv.1,hv.2.1,?_⟩
  change dist (center v) z < 7*d
  linarith [A.path_box hv.2.2,A.large]

theorem anchor_lower (A : AnchorGround V c z d) {p : ℝ} (rs : StripRSW p) (dom : Domain V) :
    p^9 ≤ (siteLaw critical).real (euclideanAnchor V c z d) :=
  (rs.physicalAnchor_lower dom (lt_of_lt_of_le (by decide : 0<5) (anchorScale_bounds A.large).1)
    A.box_in A.box_out).trans (measureReal_mono A.anchor_subset)

theorem all_domains_anchor_lower :
    ∃ q : ℝ, 0 < q ∧ ∀ {V : Set Site} {c : Site} {z : ℂ} {d : ℝ}, Domain V →
      AnchorGround V c z d → q ≤ (siteLaw critical).real (euclideanAnchor V c z d) := by
  obtain ⟨p,hp⟩ := critical_stripRSW
  exact ⟨p^9,pow_pos hp.pos _,fun dom A => A.anchor_lower hp dom⟩

end AnchorGround

#print axioms AnchorGround.all_domains_anchor_lower

end
end KiwiLean.R398.Arm

