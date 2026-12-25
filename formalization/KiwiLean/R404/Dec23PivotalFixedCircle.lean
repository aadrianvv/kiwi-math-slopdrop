import KiwiLean.R404.TriangularClockDisk
import KiwiLean.R404.TriangularArmTranslation
/-! Genuine alternating four-arm sites to a *fixed* physical circle,
not a translated observation circle. Paths start at the actual four
ordered neighbours; no color of the tested site is used. -/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel Clock

private theorem center_sum (z w:Site):center (z+w)=center z+center w := by
  apply Complex.ext
  · change equilateral (z+w) 0 = equilateral z 0+equilateral w 0
    rw [equilateral_add];rfl
  change equilateral (z+w) 1 = equilateral z 1+equilateral w 1
  rw [equilateral_add];rfl

theorem translate_tile (z t:Site) (u:ℂ) : center z+u∈tile (z+t) ↔ u∈tile t := by
  constructor
  · intro h q
    have H:=h (z+q)
    simpa only [center_sum,dist_add_left] using H
  intro h q
  have H:=h (-z+q)
  have he: center q=center z+center (-z+q):=by rw [←center_sum,add_neg_cancel_left]
  change dist (center z+u) (center (z+t)) ≤ dist (center z+u) (center q)
  rw [center_sum,he,dist_add_left,dist_add_left]
  exact H

/-- Relative sites whose absolute hexagonal tiles intersect the real circle. -/
def circleRim (z:Site) (R:ℝ):Set Site:={x|∃u∈tile x,‖center z+u‖=R}
def circleFar (z:Site) (R:ℝ):Set Site:={x|∃u∈tile x,R ≤ ‖center z+u‖}

/-- Literal physical definition, rescaling the whole closed tile rather
than just its center. -/
theorem literal_circle {R:ℝ} (rp:0<R) (z x:Site) :
    x∈circleRim z R ↔ ∃v∈tile (z+x), ‖R⁻¹ • v‖=1 := by
  have sc (v:ℂ): ‖R⁻¹ • v‖=1 ↔ ‖v‖=R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul,div_eq_iff rp.ne',one_mul]
  constructor
  · rintro ⟨u,hu,eq⟩
    exact ⟨center z+u,(translate_tile z x u).mpr hu,(sc _).mpr eq⟩
  rintro ⟨v,hv,eq⟩
  refine ⟨-center z+v,(translate_tile z x _).mp ?_,?_⟩
  · simpa only [add_neg_cancel_left] using hv
  simpa only [add_neg_cancel_left] using (sc _).mp eq

private theorem tile_inside {s z:Site} {v:ℂ} {R:ℝ} (vs:v∈tile s)
    (inside:‖center z+v‖ ≤ R) (miss:s∉circleRim z R) : ∀u∈tile s,‖center z+u‖<R := by
  intro u us
  by_contra! h
  have ivt: Icc (‖center z+v‖) (‖center z+u‖) ⊆ (fun w:ℂ=>‖center z+w‖) '' tile s :=
    (tile_convex s).isPreconnected.intermediate_value vs us (continuous_const.add continuous_id).norm.continuousOn
  exact miss (ivt ⟨inside,h⟩)

private theorem crop {R:ℝ} {z x y:Site} {V:Set Site}
    (near:‖center z+center x‖ ≤ R) (path:Walk V x y) (far:y∈circleFar z R):
    ∃t∈circleRim z R, Walk V x t := by
  by_contra none
  have aux (v:Site) (w:Walk V x v):∀u∈tile v,‖center z+u‖<R := by
    obtain ⟨hx,hw⟩:=w
    induction hw with
    | refl => exact tile_inside (center_tile _) near (fun bad=>none ⟨x,bad,Walk.refl hx⟩)
    | @tail a b prev edge ih =>
      have shared:=middle_tile edge.1
      have right:middle a b∈tile b := by
        rw [show middle a b=middle b a by unfold middle;rw [add_comm]]
        exact middle_tile (adjacent_symm edge.1)
      exact tile_inside right (ih _ shared).le (fun bad=>none ⟨b,bad,⟨hx,prev.tail edge⟩⟩)
  obtain ⟨u,hu,ge⟩:=far
  exact ge.not_gt (aux y path _ hu)

private theorem hit_le (z:Site) (R:ℝ):circleRim z R ⊆ circleFar z R := by
  rintro x ⟨u,hu,eq⟩
  exact ⟨u,hu,eq.ge⟩

private theorem seed_near {R:ℝ} {z:Site} (deep:euclideanRadius z+1 ≤ R) (i:Fin 6) :
    ‖center z+center (neighbor i)‖ ≤ R := by
  calc _ ≤ ‖center z‖+‖center (neighbor i)‖ := norm_add_le _ _
       _ = euclideanRadius z+euclideanRadius (neighbor i) := congrArg₂ (·+·) (center_norm z) (center_norm (neighbor i))
       _ ≤ euclideanRadius z+1 := add_le_add (le_refl (euclideanRadius z)) (neighbor_near i)
       _ ≤ R := deep

private theorem reaches_rim {R:ℝ} {z:Site} (deep:euclideanRadius z+1 ≤ R) {ω:Config}
    (A: Threads ω (circleFar z R)) (i:Fin 4):
    ∃t∈circleRim z R,Walk (A.region i) (neighbor (A.direction i)) t := by
  obtain ⟨t,ht,w⟩:=A.reaches i
  exact crop (seed_near deep (A.direction i)) w ht

theorem circle_first_contact {R:ℝ} {z:Site} (deep:euclideanRadius z+1 ≤ R) :
    alternating (circleRim z R)=alternating (circleFar z R) := by
  refine Subset.antisymm (alternating_mono (hit_le z R)) ?_
  rintro ω ⟨A⟩
  exact ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,reaches_rim deep A⟩⟩

theorem disk_bounds (z:Site) (R:ℝ) :
    diskExit (R+euclideanRadius z) ⊆ circleFar z R ∧
    circleFar z R ⊆ diskExit (R-euclideanRadius z-1) := by
  constructor
  · intro x hx
    refine ⟨center x,center_tile x,?_⟩
    have h:‖center x‖ ≤ ‖center z+center x‖+‖center z‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (center z+center x) (center z)
    rw [center_norm,center_norm] at h
    linarith only [h,show R+euclideanRadius z ≤ euclideanRadius x from hx]
  rintro x ⟨u,hu,h⟩
  have ua:=dist_triangle u (center x) 0
  rw [dist_zero_right,dist_zero_right,center_norm] at ua
  have nb:=norm_add_le (center z) u
  rw [center_norm] at nb
  change R-euclideanRadius z-1 ≤ euclideanRadius x
  linarith only [tile_bound hu,ua,nb,h]

def important (z:Site) (R:ℝ):Set Config := shiftConfig z ⁻¹' alternating (circleRim z R)
def prob (z:Site) (R:ℝ):ℝ := (siteLaw critical).real (important z R)

theorem real_pivotal_sandwich {R:ℝ} {z:Site} (deep:euclideanRadius z+1 ≤ R) :
    Clock.weight (diskExit (R+euclideanRadius z)) ≤ prob z R ∧
    prob z R ≤ Clock.weight (diskExit (R-euclideanRadius z-1)) := by
  have nonneg:0 ≤ euclideanRadius z:=norm_nonneg _
  have B:0 ≤ R+euclideanRadius z:=by linarith
  have m:=measurable_alternating B (disk_bounds z R).1
  have eq:prob z R = Clock.weight (circleFar z R) := by
    unfold prob important Clock.weight
    rw [circle_first_contact deep,← map_measureReal_apply (measurePreserving_shiftConfig critical z).measurable m,(measurePreserving_shiftConfig critical z).map_eq]
  rw [eq]
  exact ⟨weight_mono (disk_bounds z R).1,weight_mono (disk_bounds z R).2⟩

#print axioms literal_circle
#print axioms circle_first_contact
#print axioms real_pivotal_sandwich
end KiwiLean.R404.Triangular.PivotalTest