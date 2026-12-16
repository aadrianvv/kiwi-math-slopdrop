import KiwiLean.R400.OppositePairLocalMarking
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Topology

/-!
# The two actual one-puncture cylinders for opposite points

Use overlapping half-disks Re z < a/2 and Re z > −a/2. On
each side radially retract about its own puncture to the radius-a
tangent circle, staying in the convex underlying half-disk.
The origin lies on both circles and is fixed by both retractions.
-/

namespace KiwiLean.R400.OppositePunctureCylinder

open Set Metric Complex unitInterval
open scoped Topology
open OppositePairContour OppositePairLocalMarking

noncomputable section

/-- For the left side the coordinate increases to the right
and the tangent unit direction at zero is 1. For the right
side both conventions are reflected. -/
def sense (right : Bool) : ℝ := if right then -1 else 1

def phase (right : Bool) : ℂ := sense right

private theorem phase_norm (right : Bool) : ‖phase right‖ = 1 := by
  cases right <;> norm_num [phase, sense]

private theorem phase_square (right : Bool) : phase right * phase right = 1 := by
  cases right <;> norm_num [phase, sense]

private def half (a : ℝ) (right : Bool) : Set ℂ :=
  {z | sense right * z.re < a/2}

private def box (a : ℝ) (right : Bool) : Set ℂ := ball 0 1 ∩ half a right

/-- The patch in the actual twice-punctured source. -/
def patch (a : ℝ) (right : Bool) : Set (Source a) :=
  Subtype.val ⁻¹' half a right

abbrev Patch (a : ℝ) (right : Bool) := ↥(patch a right)

theorem patch_isOpen (a : ℝ) (right : Bool) : IsOpen (patch a right) := by
  exact (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const).preimage continuous_subtype_val

theorem patch_origin {a : ℝ} (ha : 0 < a) (right : Bool) : origin ha ∈ patch a right := by
  change sense right * (0 : ℂ).re < a/2
  simpa using half_pos ha

theorem patches_cover {a : ℝ} (ha : 0<a) (z : Source a) : ∃ right : Bool, z ∈ patch a right := by
  by_cases nonnegative : 0 ≤ (z : ℂ).re
  · refine ⟨true, ?_⟩
    change sense true * (z : ℂ).re < a/2
    simp [sense]
    linarith only [ha, nonnegative]
  · refine ⟨false, ?_⟩
    change sense false * (z : ℂ).re < a/2
    simp [sense]
    linarith only [ha, not_le.mp nonnegative]

private theorem box_convex (a : ℝ) (right : Bool) : Convex ℝ (box a right) := by
  apply (convex_ball (0 : ℂ) 1).inter
  let M : ℂ →ₗ[ℝ] ℝ := sense right • Complex.reLm
  exact convex_halfSpace_lt M.isLinear _

private theorem center_coord (a : ℝ) (right : Bool) :
    sense right * (lobeCenter a right).re = -a := by
  cases right <;> simp [sense, lobeCenter]

private theorem other_not_in_half {a : ℝ} (ha : 0 < a) (right : Bool) {z : ℂ} (side : z ∈ half a right) :
    z ≠ -lobeCenter a right := by
  intro opposite
  change sense right * z.re < a/2 at side
  rw [opposite, Complex.neg_re, mul_neg, center_coord, neg_neg] at side
  linarith only [side, ha]

private theorem box_point {a : ℝ} (ha : 0<a) (right : Bool) {z : ℂ} (inside : z ∈ box a right)
    (notCenter : z ≠ lobeCenter a right) : ‖z‖<1 ∧ z ≠ -(a : ℂ) ∧ z ≠ (a : ℂ) := by
  have outer : ‖z‖<1 := by simpa only [Metric.mem_ball, dist_zero_right] using inside.1
  have notOther := other_not_in_half ha right inside.2
  refine ⟨outer, ?_, ?_⟩
  · cases right
    · exact notCenter
    · exact notOther
  · cases right
    · simpa [lobeCenter] using notOther
    · exact notCenter

private theorem patch_inBox {a : ℝ} (right : Bool) (z : Patch a right) :
    ((z : Source a) : ℂ) ∈ box a right :=
  ⟨by simpa only [Metric.mem_ball, dist_zero_right] using z.1.2.1, z.2⟩

private theorem center_ne {a : ℝ} (right : Bool) (z : Source a) : (z : ℂ) ≠ lobeCenter a right := by
  cases right
  · exact z.2.2.1
  · exact z.2.2.2

private def unitDirection (a : ℝ) (right : Bool) (z : Source a) : ℂ :=
  ((z : ℂ) - lobeCenter a right) / (‖(z : ℂ) - lobeCenter a right‖ : ℂ)

private theorem unitDirection_norm (a : ℝ) (right : Bool) (z : Source a) :
    ‖unitDirection a right z‖ = 1 := by
  have pos : 0 < ‖(z : ℂ) - lobeCenter a right‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (center_ne right z))
  rw [unitDirection, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, div_self pos.ne']

/-- The local angular parameter is phased so the common basepoint
origin maps to 1 on each unit circle. -/
def circleDirection (a : ℝ) (right : Bool) (z : Source a) : Circle :=
  ⟨phase right * unitDirection a right z,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, phase_norm, unitDirection_norm, mul_one])⟩

theorem circleDirection_continuous (a : ℝ) (right : Bool) : Continuous (circleDirection a right) := by
  have δ : Continuous (fun z : Source a => (z : ℂ) - lobeCenter a right) :=
    continuous_subtype_val.sub continuous_const
  exact (continuous_const.mul (δ.div (Complex.continuous_ofReal.comp δ.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (center_ne right z)))))).subtype_mk _

theorem circleDirection_origin {a : ℝ} (ha : 0<a) (right : Bool) :
    circleDirection a right (origin ha) = 1 := by
  apply Subtype.ext
  change phase right * ((0 - lobeCenter a right) / (‖0 - lobeCenter a right‖ : ℂ)) = 1
  have nz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  cases right <;>
    simp [lobeCenter, phase, sense, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, nz]

private def circleValue (a : ℝ) (right : Bool) (q : Circle) : ℂ :=
  lobeCenter a right + (a : ℂ) * (phase right * (q : ℂ))

private theorem circleValue_offset_norm {a : ℝ} (ha : 0<a) (right : Bool) (q : Circle) :
    ‖(a : ℂ) * (phase right * (q : ℂ))‖ = a := by
  rw [norm_mul, norm_mul, phase_norm, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha]

private theorem circleValue_box {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) (q : Circle) :
    circleValue a right q ∈ box a right := by
  have centerNorm : ‖lobeCenter a right‖ = a := by
    cases right <;> simp [lobeCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have tri := norm_add_le (lobeCenter a right) ((a : ℂ) * (phase right * (q : ℂ)))
  rw [centerNorm, circleValue_offset_norm ha right q] at tri
  refine ⟨?_, ?_⟩
  · have bnd : ‖circleValue a right q‖ < 1 := by dsimp only [circleValue]; linarith only [tri, fit]
    simpa only [Metric.mem_ball, dist_zero_right] using bnd
  · have re : (q : ℂ).re ≤ 1 := (Complex.re_le_norm q).trans_eq (Circle.norm_coe q)
    have prod := mul_le_mul_of_nonneg_left re ha.le
    change sense right * (circleValue a right q).re < a/2
    cases right <;>
      simp [sense, circleValue, lobeCenter, phase, Complex.add_re, Complex.mul_re] <;>
      linarith only [prod, ha]

private theorem circleValue_avoidsCenter {a : ℝ} (ha : 0<a) (right : Bool) (q : Circle) :
    circleValue a right q ≠ lobeCenter a right := by
  intro sameness
  have zero : (a : ℂ) * (phase right * (q : ℂ)) = 0 := by
    dsimp only [circleValue] at sameness
    linear_combination sameness
  have h := circleValue_offset_norm ha right q
  rw [zero, norm_zero] at h
  exact ha.ne' h.symm

/-- The actual tangent circle in one patch, with basepoint zero. -/
def circleInSource {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) : C(Circle, Source a) :=
  ⟨fun q => ⟨circleValue a right q, box_point ha right (circleValue_box ha fit right q)
    (circleValue_avoidsCenter ha right q)⟩,
    (continuous_const.add (continuous_const.mul (continuous_const.mul continuous_subtype_val))).subtype_mk _⟩

theorem circleInSource_read {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) (q : Circle) :
    (circleInSource ha fit right q : ℂ) =
      lobeCenter a right + (a : ℂ) * (phase right * (q : ℂ)) := rfl

theorem circleInSource_one {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) :
    circleInSource ha fit right 1 = origin ha := by
  apply Subtype.ext
  change lobeCenter a right + (a : ℂ) * (phase right * 1) = 0
  cases right <;> simp [phase, sense, lobeCenter]

theorem circleInSource_in_patch {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) (q : Circle) :
    circleInSource ha fit right q ∈ patch a right := (circleValue_box ha fit right q).2

private def radialValue {a : ℝ} (right : Bool) (p : I × Patch a right) : ℂ :=
  (1-(p.1 : ℝ)) • ((p.2.1 : Source a) : ℂ) +
    (p.1 : ℝ) • circleValue a right (circleDirection a right p.2.1)

private theorem radialValue_box {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool)
    (p : I × Patch a right) : radialValue right p ∈ box a right :=
  box_convex a right (patch_inBox right p.2) (circleValue_box ha fit right _)
    (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)

private theorem radialValue_avoidsCenter {a : ℝ} (ha : 0<a) (right : Bool)
    (p : I × Patch a right) : radialValue right p ≠ lobeCenter a right := by
  let c := lobeCenter a right
  let z : ℂ := p.2.1
  let d := unitDirection a right p.2.1
  let r := ‖z-c‖
  let t : ℝ := (p.1 : ℝ)
  have positive : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (center_ne right p.2.1))
  have nonzero : d ≠ 0 := norm_pos_iff.mp (by rw [unitDirection_norm]; exact zero_lt_one)
  have recovers : z = c + (r : ℂ) * d := by
    change z = c + (r : ℂ) * ((z-c) / (r : ℂ))
    have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
    field_simp
    ring
  have q : phase right * (circleDirection a right p.2.1 : ℂ) = d := by
    change phase right * (phase right * d) = d
    rw [← mul_assoc, phase_square, one_mul]
  have diff : radialValue right p - c = (((1-t)*r + t*a : ℝ) : ℂ) * d := by
    change (1-t) • z + t • (c + (a : ℂ) * (phase right * (circleDirection a right p.2.1 : ℂ))) - c = _
    rw [q, recovers, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have blendPos : 0 < (1-t)*r+t*a := by
    have comparisonL := mul_le_mul_of_nonneg_left (min_le_left r a) (sub_nonneg.mpr p.1.2.2)
    have comparisonR := mul_le_mul_of_nonneg_left (min_le_right r a) p.1.2.1
    have lower : 0 < min r a := lt_min positive ha
    linarith only [comparisonL, comparisonR, lower]
  exact sub_ne_zero.mp (diff.symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr blendPos.ne') nonzero)

/-- A genuine square in the actual punctured source, radially
straightening a patch point while keeping its angle. -/
def radialRetraction {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) :
    C(I × Patch a right, Source a) := by
  refine ⟨fun p => ⟨radialValue right p, box_point ha right (radialValue_box ha fit right p)
    (radialValue_avoidsCenter ha right p)⟩, ?_⟩
  have t : Continuous (fun p : I × Patch a right => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have z : Continuous (fun p : I × Patch a right => ((p.2.1 : Source a) : ℂ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have q : Continuous (fun p : I × Patch a right =>
      circleValue a right (circleDirection a right p.2.1)) :=
    continuous_subtype_val.comp ((circleInSource ha fit right).continuous.comp
      ((circleDirection_continuous a right).comp (continuous_subtype_val.comp continuous_snd)))
  exact (((continuous_const.sub t).smul z).add (t.smul q)).subtype_mk _

theorem radialRetraction_stays {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool)
    (p : I × Patch a right) : radialRetraction ha fit right p ∈ patch a right :=
  (radialValue_box ha fit right p).2

theorem radialRetraction_zero {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool)
    (z : Patch a right) : radialRetraction ha fit right (0,z) = z.1 := by
  apply Subtype.ext
  simp [radialRetraction, radialValue]

theorem radialRetraction_one {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool)
    (z : Patch a right) :
    radialRetraction ha fit right (1,z) = circleInSource ha fit right (circleDirection a right z.1) := by
  apply Subtype.ext
  change radialValue right (1,z) = circleValue a right (circleDirection a right z.1)
  simp [radialValue]

theorem radialRetraction_origin {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool) (s : I) :
    radialRetraction ha fit right (s,⟨origin ha, patch_origin ha right⟩) = origin ha := by
  apply Subtype.ext
  change (1-(s : ℝ)) • (0 : ℂ) +
    (s : ℝ) • circleValue a right (circleDirection a right (origin ha)) = 0
  rw [circleDirection_origin ha right]
  have value := congrArg Subtype.val (circleInSource_one ha fit right)
  change circleValue a right 1 = 0 at value
  simp [value]

private theorem connector_in_patch {a : ℝ} (ha : 0<a) (fit : 2*a<1) (right : Bool)
    (z : Source a) (inside : z ∈ patch a right) :
    ∃ β : Path (origin ha) z, ∀ u, β u ∈ patch a right := by
  let arc : Path (1 : Circle) (circleDirection a right z) := PathConnectedSpace.somePath _ _
  let around := (arc.map (circleInSource ha fit right).continuous).cast
    (circleInSource_one ha fit right).symm rfl
  let inward : Path z (circleInSource ha fit right (circleDirection a right z)) :=
    ⟨⟨fun s => radialRetraction ha fit right (s,⟨z,inside⟩),
      (radialRetraction ha fit right).continuous.comp (continuous_id.prodMk continuous_const)⟩,
      radialRetraction_zero ha fit right ⟨z,inside⟩,
      radialRetraction_one ha fit right ⟨z,inside⟩⟩
  refine ⟨around.trans inward.symm, fun u => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact circleInSource_in_patch ha fit right _
  · exact radialRetraction_stays ha fit right _

private theorem middle_connector {a : ℝ} (ha : 0<a) (z : Source a)
    (inside : ∀ right, z ∈ patch a right) :
    ∃ β : Path (origin ha) z, ∀ right u, β u ∈ patch a right := by
  let Z := fun u : I => (((u : ℝ) : ℂ) * (z : ℂ))
  have inBox (right : Bool) (u : I) : Z u ∈ box a right := by
    have zeroIn : (0 : ℂ) ∈ box a right :=
      ⟨mem_ball_self zero_lt_one, patch_origin ha right⟩
    have zIn := patch_inBox right ⟨z, inside right⟩
    have scaled := box_convex a right zeroIn zIn (sub_nonneg.mpr u.2.2) u.2.1
      (sub_add_cancel (1 : ℝ) (u : ℝ))
    simpa only [smul_zero, zero_add, Complex.real_smul] using scaled
  have notLeft (u : I) : Z u ≠ lobeCenter a false :=
    other_not_in_half ha true (inBox true u).2
  let β : Path (origin ha) z :=
    ⟨⟨fun u => ⟨Z u, box_point ha false (inBox false u) (notLeft u)⟩,
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        continuous_const).subtype_mk _⟩,
      Subtype.ext (by simp [Z, origin]), Subtype.ext (by simp [Z])⟩
  exact ⟨β, fun right u => (inBox right u).2⟩

/-- At a subdivision point in the overlap use the straight path in
both patches; at a point belonging to only one patch use its cylinder.
Thus the finite path stitching has genuine compatible connectors. -/
theorem simultaneous_connectors {a : ℝ} (ha : 0<a) (fit : 2*a<1) (z : Source a) :
    ∃ β : Path (origin ha) z, ∀ right, z ∈ patch a right → ∀ u, β u ∈ patch a right := by
  by_cases left : z ∈ patch a false
  · by_cases right : z ∈ patch a true
    · have both (b : Bool) : z ∈ patch a b := by
        cases b
        · exact left
        · exact right
      obtain ⟨β, same⟩ := middle_connector ha z both
      exact ⟨β, fun b _ u => same b u⟩
    · obtain ⟨β, stay⟩ := connector_in_patch ha fit false z left
      refine ⟨β, ?_⟩
      intro b hb u
      cases b
      · exact stay u
      · exact (right hb).elim
  · have right : z ∈ patch a true := by
      obtain ⟨b, cover⟩ := patches_cover ha z
      cases b
      · exact (left cover).elim
      · exact cover
    obtain ⟨β, stay⟩ := connector_in_patch ha fit true z right
    refine ⟨β, ?_⟩
    intro b hb u
    cases b
    · exact (left hb).elim
    · exact stay u

end
end KiwiLean.R400.OppositePunctureCylinder
