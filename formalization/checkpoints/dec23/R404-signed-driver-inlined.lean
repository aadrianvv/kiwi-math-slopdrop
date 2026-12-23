import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic
import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import KiwiLean.R404.Dec23GPSFourRays
import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R398.TileBounds
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.Dec23GPSLocalBump
import KiwiLean.R404.Dec23GPSSignedUnmarkedDriver
import KiwiLean.R404.Dec23GPSSharpRate
/-! Identifiability from convergent first-moment probes, without assuming
that either a shape ratio or an individual unknown amplitude converges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.PivotalCalibration

private theorem fixed_approximation {f : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, ∀ᶠ R in atTop, |f R-z| < ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hp
  obtain ⟨z,hz⟩ := h (ε/2) (half_pos hp)
  refine ⟨{x : ℝ | |x-z| < ε/2},hz,?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  have xx := abs_lt.mp (show |x-z| < ε/2 from hx)
  have yy := abs_lt.mp (show |y-z| < ε/2 from hy)
  exact abs_lt.mpr ⟨by linarith only [xx.1,yy.2],by linarith only [xx.2,yy.1]⟩

/-- Only probes at fixed positive scale have a limit. Their limiting
values can vary arbitrarily with the scale. -/
theorem of_convergent_probes {g:ℝ→ℝ} {d l U:ℝ} (dp:0<d) (lp:0<l)
    (bounds:∀ᶠ R in atTop,g R∈Icc l U)
    (probes:∀ε:ℝ,0<ε → ∃m:ℝ→ℝ,∃a:ℝ,Tendsto m atTop (𝓝 a) ∧
      ∀ᶠ R in atTop,|g R*m R-d|<ε) :
    ∃c∈Icc l U, Tendsto g atTop (𝓝 c) := by
  let f (R:ℝ):=d/g R
  have lower:0<U := by obtain ⟨R,hR⟩:=bounds.exists;exact lp.trans_le (hR.1.trans hR.2)
  have approx:∀ε:ℝ,0<ε → ∃a:ℝ,∀ᶠ R in atTop,|f R-a|<ε := by
    intro ε ep
    obtain ⟨m,a,lim,close⟩:=probes (ε*l/2) (by positivity)
    refine ⟨a,?_⟩
    filter_upwards [bounds, close, Metric.tendsto_nhds.mp lim (ε/2) (half_pos ep)] with R b c n
    rw [Real.dist_eq] at n
    have gp:=lp.trans_le b.1
    have half:|f R-m R|<ε/2 := by
      have eq:f R-m R=(d-g R*m R)/g R := by dsimp only [f];field_simp
      rw [eq,abs_div,abs_of_pos gp,abs_sub_comm,div_lt_iff₀ gp]
      calc _ < ε*l/2 := c
           _ = (ε/2)*l := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left b.1 (half_pos ep).le
    exact (abs_sub_le (f R) (m R) a).trans_lt ((add_lt_add half n).trans_eq (add_halves ε))
  obtain ⟨L,lim⟩:=fixed_approximation approx
  have Llo:d/U ≤ L := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [bounds] with R b
    exact div_le_div_of_nonneg_left dp.le (lp.trans_le b.1) b.2
  have Lp:0<L:=(div_pos dp lower).trans_le Llo
  have fin:Tendsto g atTop (𝓝 (d/L)) := by
    refine (tendsto_const_nhds.div lim Lp.ne').congr' ?_
    filter_upwards [bounds] with R b
    have gp:=lp.trans_le b.1
    change d/(d/g R)=g R
    field_simp [dp.ne',gp.ne']
  exact ⟨d/L,⟨le_of_tendsto_of_tendsto tendsto_const_nhds fin (bounds.mono (fun _ h=>h.1)),
    le_of_tendsto_of_tendsto fin tendsto_const_nhds (bounds.mono (fun _ h=>h.2))⟩,fin⟩

#print axioms of_convergent_probes
end KiwiLean.R404.PivotalCalibration
/-! An actual continuous compact axial tent for the triangular lattice.
The finite sum has an explicit leading area, without a smooth-domain
lattice point estimate or an unidentified normalization constant. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm

def box (m:ℕ) : Finset Site := (finite_boxAround 0 m).toFinset

@[simp] theorem mem_box {x:Site} {m:ℕ} : x∈box m ↔ siteRadius x ≤ m := by
  simp only [box,Set.Finite.mem_toFinset,boxAround,Set.mem_ofPred_eq,latticeDist,sub_zero]

theorem card_box (m:ℕ) : (box m).card=(2*m+1)^2 :=
  (Set.ncard_eq_toFinset_card _ (finite_boxAround 0 m)).symm.trans (ncard_boxAround _ _)

def raw (t:ℝ) (m:ℕ) : ℝ := ∑ x ∈ box m,(t-(siteRadius x:ℝ))

theorem grow (m:ℕ) : raw (m+1:ℕ) (m+1)=raw m m+(2*(m:ℝ)+1)^2 := by
  have sub:box m⊆box (m+1):=fun _ h=>mem_box.mpr (Nat.le_succ_of_le (mem_box.mp h))
  have cut:raw (m+1:ℕ) m=raw (m+1:ℕ) (m+1) := by
    refine Finset.sum_subset sub ?_
    intro x h hx
    have le:=mem_box.mp h
    have gt:=not_le.mp (fun h'=>hx (mem_box.mpr h'))
    have eq:siteRadius x=m+1:=by omega
    rw [eq,sub_self]
  rw [←cut]
  unfold raw
  simp only [Nat.cast_add,Nat.cast_one,show ∀a b:ℝ,a+1-b=(a-b)+1 from fun a b=>by ring,
    Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,card_box,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]

theorem exact_pyramid (m:ℕ) : raw m m=(4*(m:ℝ)^3-(m:ℝ))/3 := by
  induction m with
  | zero =>
    have H:raw 0 0=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [show siteRadius x=0 from Nat.le_zero.mp (mem_box.mp hx)];simp
    simpa only [Nat.cast_zero,zero_pow (by decide : 3≠0),mul_zero,sub_zero,zero_div] using H
  | succ m ih => rw [grow,ih];push_cast;ring

theorem raw_sandwich {t:ℝ} (tp:0≤t) :
    (4*(⌊t⌋₊:ℝ)^3-(⌊t⌋₊:ℝ))/3 ≤ raw t ⌊t⌋₊ ∧
    raw t ⌊t⌋₊ ≤ (4*((⌊t⌋₊:ℝ)+1)^3-((⌊t⌋₊:ℝ)+1))/3 := by
  let m:=⌊t⌋₊
  have tm:(m:ℝ) ≤ t:=Nat.floor_le tp
  have mt:t < (m:ℝ)+1:=Nat.lt_floor_add_one t
  change _ ≤ raw t m ∧ raw t m ≤ _
  rw [←exact_pyramid m,show (⌊t⌋₊:ℝ)+1=((m+1:ℕ):ℝ) by simp [m],←exact_pyramid (m+1)]
  refine ⟨Finset.sum_le_sum (fun _ _=>sub_le_sub_right tm _),?_⟩
  have sub:box m⊆box (m+1):=fun _ h=>mem_box.mpr (Nat.le_succ_of_le (mem_box.mp h))
  calc raw t m ≤ raw (m+1:ℕ) m := by
        apply Finset.sum_le_sum
        intro x _
        exact sub_le_sub_right (by simpa only [Nat.cast_add,Nat.cast_one] using mt.le) _
       _ ≤ raw (m+1:ℕ) (m+1) := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x hx _=>sub_nonneg.mpr (by exact_mod_cast mem_box.mp hx))

theorem pyramid_density : Tendsto (fun t:ℝ=>raw t ⌊t⌋₊ /t^3) atTop (𝓝 (4/3:ℝ)) := by
  let m (t:ℝ):=(⌊t⌋₊:ℝ)
  have f:Tendsto (fun t:ℝ=>m t/t) atTop (𝓝 1):=tendsto_nat_floor_div_atTop
  have finv:Tendsto (fun t:ℝ=>1/t) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0))
  have f':Tendsto (fun t:ℝ=>(m t+1)/t) atTop (𝓝 1) := by simpa only [add_div,add_zero] using f.add finv
  have poly (w:ℝ→ℝ) (fw:Tendsto (fun t=>w t/t) atTop (𝓝 1)) :
      Tendsto (fun t=>(4*(w t)^3-w t)/3/t^3) atTop (𝓝 (4/3:ℝ)) := by
    have g:=(((fw.pow 3).const_mul 4).sub (fw.mul (finv.pow 2))).div_const 3
    simp only [one_pow,mul_one,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at g
    refine g.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t tp
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (poly m f) (poly (fun t=>m t+1) f')
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    exact div_le_div_of_nonneg_right (raw_sandwich h.le).1 (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  exact div_le_div_of_nonneg_right (raw_sandwich h.le).2 (by positivity)

#print axioms exact_pyramid
#print axioms pyramid_density
end KiwiLean.R404.Triangular.PivotalTest

/-! Elementary triangular Voronoi geometry in the very same namespace as
the established peeling/barrier proofs. Proofs of separation and vertex
midpoints depend on no complex-analytic conformal chart construction. -/
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

private theorem gps_center_diff (x y : Site) :
    dist (center x) (center y) = euclideanRadius (x-y) := by
  rw [center_dist,dist_eq_norm,euclideanRadius]
  have h : equilateral (x-y) + equilateral y = equilateral x := by rw [← equilateral_add,sub_add_cancel]
  rw [eq_sub_iff_add_eq.mpr h]

theorem unit_distance {x y : Site} (e : adjacent x y) : dist (center x) (center y) = 1 := by
  obtain ⟨d,h|h⟩ := adjacent_has_unit_orientation e
  · rw [dist_comm,gps_center_diff,h,add_sub_cancel_left,euclideanRadius_unit]
  · rw [gps_center_diff,h,add_sub_cancel_left,euclideanRadius_unit]

theorem separated {x y : Site} (ne : x ≠ y) : 1 ≤ dist (center x) (center y) := by
  rw [gps_center_diff,← center_norm]
  exact GPSRays.separated_center (sub_ne_zero.mpr ne)

def middle (x y : Site) := (center x + center y)/2

theorem middle_tile {x y : Site} (e : adjacent x y) : middle x y ∈ tile x := by
  have eq : dist (middle x y) (center x) = 1/2 := by
    rw [dist_eq_norm,show middle x y - center x = (center y - center x)/2 by unfold middle;ring,
      norm_div,Complex.norm_ofNat,← dist_eq_norm,unit_distance (adjacent_symm e)]
  intro t
  rcases eq_or_ne x t with rfl|ne
  · exact le_rfl
  · have tr := dist_triangle (center x) (middle x y) (center t)
    rw [dist_comm (center x) (middle x y)] at tr
    linarith only [tr,eq,separated ne]

theorem center_tile (x : Site) : center x ∈ tile x := by
  intro t
  rw [dist_self]
  exact dist_nonneg

theorem affine_distances (x y v w : ℂ) (a b : ℝ) (ab : a+b=1) :
    dist (a • v + b • w) x ^ 2 - dist (a • v + b • w) y ^ 2 =
      a * (dist v x ^ 2 - dist v y ^ 2) + b * (dist w x ^ 2 - dist w y ^ 2) := by
  rw [show b = 1-a by linarith only [ab]]
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem tile_convex (s : Site) : Convex ℝ (tile s) := by
  intro v hv w hw a b ha hb ab t
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,← sub_nonpos,affine_distances _ _ _ _ _ _ ab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hv t) 2)))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hw t) 2)))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel


/-!
# Single-hexagon alternating paths for the critical percolation clock

Start at four distinct neighbors in counterclockwise order, with
either starting color. The central site is not read. Paths may be
shortened at first contact; in particular this is a finite cylinder
when the target contains the outside of a bounded set.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Function
open scoped Classical
noncomputable section

/-- The basis vectors of the embedding are 1 and exp(iπ/3). -/
def neighbor : Fin 6 → Site := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem neighbor_adjacent (i : Fin 6) : adjacent 0 (neighbor i) := by
  fin_cases i <;> norm_num [neighbor,adjacent]

theorem neighbor_near (i : Fin 6) : euclideanRadius (neighbor i) ≤ 1 := by
  simpa only [euclideanRadius_zero,zero_add] using adjacent_euclideanRadius_le (neighbor_adjacent i)

theorem neighbor_injective : Injective neighbor := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [neighbor]

def parityColor (first : Bool) (i : Fin 4) : Bool :=
  if i.val % 2 = 0 then first else !first

structure Threads (ω : Config) (target : Set Site) where
  direction : Fin 4 → Fin 6
  ordered : StrictMono direction
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x ∈ region i, x ≠ 0 ∧ ω x = parityColor first i
  reaches : ∀ i, ∃ t ∈ target, Walk (region i) (neighbor (direction i)) t

def alternating (target : Set Site) : Set Config := {ω | Nonempty (Threads ω target)}

def weight (target : Set Site) : ℝ := (siteLaw critical).real (alternating target)

variable {T S U : Set Site} {ω ν : Config}

theorem alternating_mono (h : S ⊆ T) : alternating S ⊆ alternating T := by
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,?_⟩⟩
  intro i
  obtain ⟨t,ht,w⟩ := A.reaches i
  exact ⟨t,h ht,w⟩

theorem weight_mono (h : S ⊆ T) : weight S ≤ weight T :=
  measureReal_mono (alternating_mono h) (measure_ne_top _ _)

theorem weight_nonneg (T : Set Site) : 0 ≤ weight T := measureReal_nonneg

theorem weight_le_one (T : Set Site) : weight T ≤ 1 := measureReal_le_one

theorem Threads.transfer (A : Threads ω T) (eq : EqOn ω ν (U \ {0}))
    (reach : ∀ i, ∃ t ∈ S, Walk (A.region i ∩ U) (neighbor (A.direction i)) t) :
    ν ∈ alternating S := by
  refine ⟨⟨A.direction,A.ordered,A.first,fun i => A.region i ∩ U,?_,?_,reach⟩⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  intro i x hx
  obtain ⟨nz,col⟩ := A.colored i x hx.1
  exact ⟨nz,(eq ⟨hx.2,nz⟩).symm.trans col⟩

/-- Restrict to the disk before changing any colors. The first
contact is within one unit of the cutoff (or the initial site). -/
theorem short_path {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T)
    {x y : Site} (near : euclideanRadius x ≤ 1)
    (w : Walk U x y) (hit : y ∈ T) :
    ∃ t ∈ T, Walk (U ∩ {z | euclideanRadius z < B+2}) x t := by
  let V := U ∩ {z | euclideanRadius z < B+2}
  have step (z : Site) (h : Walk U x z) :
      (∃ t ∈ T, Walk V x t) ∨ (z ∉ T ∧ Walk V x z) := by
    obtain ⟨a,p⟩ := h
    induction p with
    | refl =>
      have a' : x ∈ V := ⟨a,show euclideanRadius x < B+2 by linarith only [hb,near]⟩
      by_cases good : x ∈ T
      · exact Or.inl ⟨x,good,Walk.refl a'⟩
      exact Or.inr ⟨good,Walk.refl a'⟩
    | @tail y z _ edge ih =>
      rcases ih with ok | ⟨no,prev⟩
      · exact Or.inl ok
      have small : euclideanRadius y < B := lt_of_not_ge (fun bad => no (bound y bad))
      have zV : z ∈ V := ⟨edge.2,show euclideanRadius z < B+2 by
        linarith only [adjacent_euclideanRadius_le edge.1,small]⟩
      by_cases good : z ∈ T
      · exact Or.inl ⟨z,good,prev.tail edge.1 zV⟩
      exact Or.inr ⟨good,prev.tail edge.1 zV⟩
  exact (step y w).resolve_right (fun h => h.1 hit)

theorem reads_alternating {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T) :
    ReadsColors ({z | euclideanRadius z < B+2} \ {0}) (alternating T) := by
  have move {ω ν : Config} (eq : EqOn ω ν ({z | euclideanRadius z < B+2} \ {0}))
      (h : ω ∈ alternating T) : ν ∈ alternating T := by
    obtain ⟨A⟩ := h
    apply A.transfer eq
    intro i
    obtain ⟨t,ht,w⟩ := A.reaches i
    exact short_path hb bound (neighbor_near _) w ht
  intro ω ν eq
  exact ⟨move eq,move eq.symm⟩

theorem measurable_alternating {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T) :
    MeasurableSet (alternating T) :=
  (reads_alternating hb bound).measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

end
end KiwiLean.R404.Triangular.Clock


/-!
# The clock's physical square and the single-site source

The target is the boundary of the actual square of side two at
mesh 1/R. This is not a max-coordinate box in the lattice basis.
Stopping at the first touching hexagon gives the same event as
reaching an exterior tile, including tangencies.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open MeasureTheory Set Real
open scoped Classical
noncomputable section

def square (z : ℂ) : ℝ := max |z.re| |z.im|

theorem square_continuous : Continuous square :=
  (Complex.continuous_re.abs).max (Complex.continuous_im.abs)

theorem square_le_norm (z : ℂ) : square z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem norm_le_square (z : ℂ) : ‖z‖ ≤ 2*square z := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem square_scale {h : ℝ} (hh : 0 ≤ h) (z : ℂ) : square (h • z) = h*square z := by
  simp only [square,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hh,
    mul_max_of_nonneg _ _ hh]

/-- Every tile hit by the boundary of the square in lattice units. -/
def rim (R : ℝ) : Set Site := {s | ∃ z ∈ tile s, square z = R}

/-- The equivalent unbounded target for the first-exit description. -/
def exterior (R : ℝ) : Set Site := {s | ∃ z ∈ tile s, R ≤ square z}

def diskExit (R : ℝ) : Set Site := {s | R ≤ euclideanRadius s}

/-- Unit-square boundary hit at mesh h. Scaling maps the whole closed
Voronoi cell, not just the point at its center. -/
def unitRim (h : ℝ) : Set Site := {s | ∃ z ∈ tile s, square (h • z) = 1}

def fourArm (R : ℝ) : ℝ := weight (unitRim R⁻¹)

theorem unitRim_eq {R : ℝ} (hp : 0 < R) : unitRim R⁻¹ = rim R := by
  ext s
  change (∃ z ∈ tile s, square (R⁻¹ • z) = 1) ↔ ∃ z ∈ tile s, square z = R
  simp only [square_scale (inv_nonneg.mpr hp.le),← div_eq_inv_mul,div_eq_iff hp.ne',one_mul]

private theorem tile_inside {s : Site} {z : ℂ} {R : ℝ}
    (zs : z ∈ tile s) (inside : square z ≤ R) (miss : s ∉ rim R) :
    ∀ w ∈ tile s, square w < R := by
  intro w ws
  by_contra! h
  have ivt := (tile_convex s).isPreconnected.intermediate_value zs ws
    square_continuous.continuousOn
  exact miss (ivt ⟨inside,h⟩)

theorem hit_rim {R : ℝ} {x y : Site} {V : Set Site} (near : square (center x) ≤ R)
    (w : Walk V x y) (far : y ∈ exterior R) :
    ∃ t ∈ rim R, Walk V x t := by
  by_contra none
  have go (y : Site) (path : Walk V x y) : ∀ z ∈ tile y, square z < R := by
    obtain ⟨mem,h⟩ := path
    induction h with
    | refl => exact tile_inside (center_tile _) near (fun bad => none ⟨x,bad,Walk.refl mem⟩)
    | @tail a b prev edge ih =>
      have shared := middle_tile edge.1
      have shared' : middle a b ∈ tile b := by
        rw [show middle a b = middle b a by unfold middle;rw [add_comm]]
        exact middle_tile (adjacent_symm edge.1)
      exact tile_inside shared' (ih _ shared).le
        (fun bad => none ⟨b,bad,⟨mem,prev.tail edge⟩⟩)
  obtain ⟨z,hz,h⟩ := far
  exact h.not_gt (go y w _ hz)

theorem rim_eq_exterior {R : ℝ} (hr : 1 ≤ R) :
    alternating (rim R) = alternating (exterior R) := by
  apply Subset.antisymm
  · apply alternating_mono
    rintro s ⟨z,hz,h⟩
    exact ⟨z,hz,h.ge⟩
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,?_⟩⟩
  intro i
  obtain ⟨t,ht,w⟩ := A.reaches i
  refine hit_rim ?_ w ht
  exact (square_le_norm _).trans ((center_norm _).trans_le ((neighbor_near _).trans hr))

theorem exterior_sandwich (R : ℝ) :
    diskExit (2*R) ⊆ exterior R ∧ exterior R ⊆ diskExit (R-1) := by
  constructor
  · intro s hs
    refine ⟨center s,center_tile s,?_⟩
    have le := norm_le_square (center s)
    rw [center_norm] at le
    linarith only [le,show 2*R ≤ euclideanRadius s from hs]
  rintro s ⟨z,hz,h⟩
  have tr := dist_triangle z (center s) 0
  rw [dist_zero_right,dist_zero_right,center_norm] at tr
  change R-1 ≤ euclideanRadius s
  linarith only [tr,tile_bound hz,h,square_le_norm z]

theorem alternating_unit {R : ℝ} (hr : 1 ≤ R) :
    alternating (unitRim R⁻¹) = alternating (exterior R) := by
  rw [unitRim_eq (zero_lt_one.trans_le hr),rim_eq_exterior hr]

theorem fourArm_eq {R : ℝ} (hr : 1 ≤ R) : fourArm R = weight (exterior R) := by
  unfold fourArm weight
  rw [alternating_unit hr]

theorem reads_unit {R : ℝ} (hr : 1 ≤ R) :
    ReadsColors ({z | euclideanRadius z < 2*R+2} \ {0}) (alternating (unitRim R⁻¹)) := by
  rw [alternating_unit hr]
  exact reads_alternating (by linarith only [hr]) (fun _ h => (exterior_sandwich R).1 h)

theorem measurable_unit {R : ℝ} (hr : 1 ≤ R) : MeasurableSet (alternating (unitRim R⁻¹)) :=
  (reads_unit hr).measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

end
end KiwiLean.R404.Triangular.Clock


/-!
# Removing a bounded discretization error in the four-arm disk law

An external disk theorem can be stated for any family of outside
masks whose rims stay within a fixed number of lattice spacings
of the target circle. A sandwich gives the same constant for
center cutoff. The square then has positive, bounded normalized
mass, without inferring the existence of its limit from this alone.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def Sharp (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun R : ℝ => f R * R^(5/4:ℝ)) atTop (𝓝 c)

theorem Sharp.shift {f : ℝ → ℝ} {c : ℝ} (H : Sharp f c) (a : ℝ) :
    Sharp (fun R => f (R+a)) c := by
  have shift : Tendsto (fun R : ℝ => R+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have err : Tendsto (fun R : ℝ => a*(R+a)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp shift).const_mul a
  have ratio : Tendsto (fun R : ℝ => R/(R+a)) atTop (𝓝 1) := by
    have d : Tendsto (fun R : ℝ => 1-a*(R+a)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub err
    refine d.congr' ?_
    filter_upwards [shift.eventually (eventually_gt_atTop (0:ℝ))] with R pos
    change 0 < R+a at pos
    field_simp
    ring
  have ratio' : Tendsto (fun R : ℝ => (R/(R+a))^(5/4:ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p := (5/4:ℝ)) (Or.inl one_ne_zero)
  unfold Sharp at H ⊢
  have p := (H.comp shift).mul ratio'
  rw [mul_one] at p
  refine p.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),shift.eventually (eventually_gt_atTop (0:ℝ))]
    with R rp pos
  change 0 < R+a at pos
  change f (R+a)*(R+a)^(5/4:ℝ)*(R/(R+a))^(5/4:ℝ) = _
  rw [Real.div_rpow rp.le pos.le]
  have h := Real.rpow_pos_of_pos pos (5/4:ℝ)
  field_simp

theorem Sharp.dilate {f : ℝ → ℝ} {c b : ℝ} (H : Sharp f c) (hb : 0 < b) :
    Sharp (fun R => f (b*R)) (c/b^(5/4:ℝ)) := by
  have scale : Tendsto (fun R : ℝ => b*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  unfold Sharp at H ⊢
  refine ((H.comp scale).div_const (b^(5/4:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  change f (b*R)*(b*R)^(5/4:ℝ)/b^(5/4:ℝ) = _
  rw [Real.mul_rpow hb.le rp.le]
  have h := Real.rpow_pos_of_pos hb (5/4:ℝ)
  field_simp

/-- The input disk theorem, with its precise outside mask kept as
a parameter. Only the bounded rim error is needed to change masks. -/
structure DiskInput (T : ℝ → Set Site) (C d : ℝ) : Prop where
  positive : 0 < d
  rim : ∀ᶠ R in atTop, diskExit (R+C) ⊆ T R ∧ T R ⊆ diskExit (R-C)
  asymptotic : Sharp (fun R => weight (T R)) d

variable {T : ℝ → Set Site} {C d : ℝ}

theorem DiskInput.center (h : DiskInput T C d) : Sharp (fun R => weight (diskExit R)) d := by
  have lo := h.asymptotic.shift C
  have hi := h.asymptotic.shift (-C)
  have plus : Tendsto (fun R : ℝ => R+C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have minus : Tendsto (fun R : ℝ => R+(-C)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [plus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
    exact mul_le_mul_of_nonneg_right (weight_mono (by
      simpa only [add_sub_cancel_right] using s.2)) (Real.rpow_nonneg rp.le _)
  filter_upwards [minus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
  exact mul_le_mul_of_nonneg_right (weight_mono (by
    simpa only [neg_add_cancel_right] using s.1)) (Real.rpow_nonneg rp.le _)

theorem DiskInput.control (h : DiskInput T C d) :
    ∀ᶠ R : ℝ in atTop,
      0 < weight (diskExit R) ∧
      (d/(2:ℝ)^(5/4:ℝ))/2 ≤ weight (exterior R)*R^(5/4:ℝ) ∧
      weight (exterior R)*R^(5/4:ℝ) ≤ d+1 := by
  have hc := h.center
  have low := hc.dilate (b := 2) (by norm_num)
  have high := hc.shift (-1)
  have pos := h.positive
  have small : 0 < d/(2:ℝ)^(5/4:ℝ) := by positivity
  unfold Sharp at hc low high
  filter_upwards [hc.eventually (eventually_gt_nhds pos),
    low.eventually (eventually_gt_nhds (half_lt_self small)),
    high.eventually (eventually_lt_nhds (show d < d+1 by linarith)),
    eventually_gt_atTop (0:ℝ)] with R hp hl hu rp
  have nn := Real.rpow_nonneg rp.le (5/4:ℝ)
  obtain ⟨le,ge⟩ := exterior_sandwich R
  rw [sub_eq_add_neg] at ge
  refine ⟨?_,hl.le.trans (mul_le_mul_of_nonneg_right (weight_mono le) nn),
    (mul_le_mul_of_nonneg_right (weight_mono ge) nn).trans hu.le⟩
  exact pos_of_mul_pos_left hp nn

end
end KiwiLean.R404.Triangular.Clock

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
    weight (diskExit (R+euclideanRadius z)) ≤ prob z R ∧
    prob z R ≤ weight (diskExit (R-euclideanRadius z-1)) := by
  have nonneg:0 ≤ euclideanRadius z:=norm_nonneg _
  have B:0 ≤ R+euclideanRadius z:=by linarith
  have m:=measurable_alternating B (disk_bounds z R).1
  have eq:prob z R = weight (circleFar z R) := by
    unfold prob important weight
    rw [circle_first_contact deep,← map_measureReal_apply (measurePreserving_shiftConfig critical z).measurable m,(measurePreserving_shiftConfig critical z).map_eq]
  rw [eq]
  exact ⟨weight_mono (disk_bounds z R).1,weight_mono (disk_bounds z R).2⟩

#print axioms literal_circle
#print axioms circle_first_contact
#print axioms real_pivotal_sandwich
end KiwiLean.R404.Triangular.PivotalTest
/-! An actual fixed bounded continuous test in the equilateral complex plane.
The axial tent is evaluated on mesh vertices exactly, including its support
and full deterministic Riemann normalization. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm

def axial (z:ℂ) : ℝ := max |z.re-z.im/sqrt 3| |2*z.im/sqrt 3|

theorem axial_nonneg (z:ℂ) : 0 ≤ axial z := (abs_nonneg _).trans (le_max_left _ _)
theorem continuous_axial : Continuous axial := by unfold axial;fun_prop

theorem axial_smul {t:ℝ} (tp:0≤t) (z:ℂ) : axial (t • z)=t*axial z := by
  simp only [axial,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [show t*z.re-t*z.im/sqrt 3=t*(z.re-z.im/sqrt 3) by ring,
      show 2*(t*z.im)/sqrt 3=t*(2*z.im/sqrt 3) by ring,abs_mul,abs_mul,abs_of_nonneg tp,mul_max_of_nonneg _ _ tp]

theorem axial_center (x:Site): axial (center x)=(siteRadius x:ℝ) := by
  have sp:0<sqrt 3:=by positivity
  have im:(sqrt 3*(x.2:ℝ)/2)/sqrt 3=(x.2:ℝ)/2:=by field_simp
  have im':2*(sqrt 3*(x.2:ℝ)/2)/sqrt 3=(x.2:ℝ):=by field_simp
  have cast (n:ℤ):(n.natAbs:ℝ)=|(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z:ℤ=>(z:ℝ)) (Int.natCast_natAbs n)
  change max |(x.1:ℝ)+x.2/2-(sqrt 3*(x.2:ℝ)/2)/sqrt 3| |2*(sqrt 3*(x.2:ℝ)/2)/sqrt 3| = _
  rw [im,im',add_sub_cancel_right]
  simp only [siteRadius,Nat.cast_max,cast]

theorem norm_le_three_axial (z:ℂ):‖z‖ ≤ 3*axial z := by
  have sp:0<sqrt 3:=by positivity
  have less:sqrt 3 ≤ 2:=by rw [Real.sqrt_le_iff];norm_num
  have A: |z.re-z.im/sqrt 3| ≤ axial z:=le_max_left _ _
  have B: |2*z.im/sqrt 3| ≤ axial z:=le_max_right _ _
  rw [abs_div,abs_mul,abs_of_pos sp,abs_of_pos (by norm_num : (0:ℝ)<2)] at B
  have B':2*|z.im| ≤ axial z*sqrt 3:=(div_le_iff₀ sp).mp B
  have I:|z.im| ≤ axial z:=by linarith only [B',mul_le_mul_of_nonneg_left less (axial_nonneg z)]
  have I':|z.im/sqrt 3| ≤ axial z:=by
    rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
    linarith only [B',abs_nonneg z.im]
  have re:=abs_add_le (z.re-z.im/sqrt 3) (z.im/sqrt 3)
  rw [sub_add_cancel] at re
  linarith only [Complex.norm_le_abs_re_add_abs_im z,A,I,I',re]

def hat (b:ℝ) (z:ℂ):ℝ:=max 0 (1-axial z/b)
theorem hat_mem {b:ℝ} (bp:0<b) (z:ℂ):hat b z∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (sub_le_self _ (div_nonneg (axial_nonneg z) bp.le))⟩

def bump (b:ℝ) (bp:0<b):ℂ →ᵇ ℝ:=
  BoundedContinuousFunction.ofNormedAddCommGroup (hat b) (continuous_const.max (continuous_const.sub (continuous_axial.div_const b))) 1
    (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hat_mem bp z).1];exact (hat_mem bp z).2)

theorem bump_zero_of_far {b:ℝ} (bp:0<b) {z:ℂ} (far:3*b ≤ ‖z‖):bump b bp z=0 := by
  apply max_eq_left
  have h:b ≤ axial z:=by linarith only [far,norm_le_three_axial z]
  linarith only [(le_div_iff₀ bp).mpr (show 1*b ≤ axial z by simpa only [one_mul] using h)]

def mesh (R:ℝ) (x:Site):ℂ:=R⁻¹ • center x
def bumpVolume (b R:ℝ) (bp:0<b):ℝ:=(∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x))/R^2

theorem sample {b R:ℝ} (bp:0<b) (rp:0<R) (x:Site):
    bump b bp (mesh R x)=max 0 (1-(siteRadius x:ℝ)/(b*R)) := by
  change max 0 (1-axial (R⁻¹ • center x)/b)=_
  rw [axial_smul (inv_nonneg.mpr rp.le),axial_center]
  congr 2
  ring

theorem sample_off {b R:ℝ} (bp:0<b) (rp:0<R) {x:Site} (out:x∉box ⌊b*R⌋₊):
    bump b bp (mesh R x)=0 := by
  rw [sample bp rp]
  apply max_eq_left
  have gt:b*R < (siteRadius x:ℝ):=lt_of_not_ge (fun h=>out (mem_box.mpr ((Nat.le_floor_iff (mul_pos bp rp).le).mpr h)))
  linarith only [(lt_div_iff₀ (mul_pos bp rp)).mpr (show 1*(b*R)<(siteRadius x:ℝ) by simpa only [one_mul] using gt)]

theorem volume_limit {b:ℝ} (bp:0<b) : Tendsto (fun R=>bumpVolume b R bp) atTop (𝓝 (4/3*b^2)) := by
  have dil:Tendsto (fun R:ℝ=>b*R) atTop atTop := (tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
  refine ((pyramid_density.comp dil).mul_const (b^2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  have sum:(∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x))=raw (b*R) ⌊b*R⌋₊/(b*R) := by
    rw [raw,Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have le:(siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    have one:(siteRadius x:ℝ)/(b*R) ≤ 1:=(div_le_one (mul_pos bp rp)).mpr le
    rw [sample bp rp,max_eq_right (sub_nonneg.mpr one)]
    field_simp
  change raw (b*R) ⌊b*R⌋₊/(b*R)^3*b^2=_ 
  rw [bumpVolume,sum]
  field_simp

#print axioms axial_center
#print axioms bump_zero_of_far
#print axioms sample_off
#print axioms volume_limit
end KiwiLean.R404.Triangular.PivotalTest
/-! Disk-to-square sharp calibration using GPS's *unmarked fixed-annulus*
pivotal-measure observable. No domain-shape ratio, coupling comparison,
or square asymptotic is postulated. The stochastic prior is required only
for a single round annulus and a one-parameter family of fixed tests. -/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock

def firstMoment (b R:ℝ) (bp:0<b) : ℝ :=
    (∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R)/(R^2*fourArm R)

def ProbeConvergence : Prop := ∀b:ℝ,∀bp:0<b,b<1/8 → ∃a:ℝ,
    Tendsto (fun R=>firstMoment b R bp) atTop (𝓝 a)

private theorem choose_probe {d ε:ℝ} (ep:0<ε) :
    ∃b:ℝ,0<b ∧ b<1/8 ∧
      |d/(1+3*b)^(5/4:ℝ)-d|<ε/2 ∧ |d/(1-3*b)^(5/4:ℝ)-d|<ε/2 := by
  have inv:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have three:=inv.const_mul 3
  rw [mul_zero] at three
  have one:Tendsto (fun t:ℝ=>1+3*t⁻¹) atTop (𝓝 1):=by simpa only [add_zero] using tendsto_const_nhds.add three
  have two:Tendsto (fun t:ℝ=>1-3*t⁻¹) atTop (𝓝 1):=by simpa only [sub_zero] using tendsto_const_nhds.sub three
  have amp (w:ℝ→ℝ) (lim:Tendsto w atTop (𝓝 1)) :
      Tendsto (fun t=>d/(w t)^(5/4:ℝ)) atTop (𝓝 d) := by
    have p:=lim.rpow_const (p:=(5/4:ℝ)) (Or.inl one_ne_zero)
    rw [one_rpow] at p
    have h:Tendsto (fun q:ℝ=>d*((w q)^(5/4:ℝ))⁻¹) atTop (𝓝 (d*(1:ℝ)⁻¹)) := (p.inv₀ one_ne_zero).const_mul d
    simpa only [inv_one,mul_one,div_eq_mul_inv] using h
  have good:∀ᶠ t:ℝ in atTop,0<t ∧ t⁻¹<1/8 ∧
      |d/(1+3*t⁻¹)^(5/4:ℝ)-d|<ε/2 ∧ |d/(1-3*t⁻¹)^(5/4:ℝ)-d|<ε/2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),inv.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8)),
      Metric.tendsto_nhds.mp (amp _ one) (ε/2) (half_pos ep),
      Metric.tendsto_nhds.mp (amp _ two) (ε/2) (half_pos ep)] with t tp small x y
    rw [Real.dist_eq] at x y
    exact ⟨tp,small,x,y⟩
  obtain ⟨t,tp,small,lo,hi⟩:=good.exists
  exact ⟨t⁻¹,inv_pos.mpr tp,small,lo,hi⟩

private theorem weighted_sandwich {b R:ℝ} (bp:0<b) (bsmall:b<1/8) (rp:0<R)
    (big:1 ≤ b*R) :
    let W:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)
    let V:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R
    weight (diskExit ((1+3*b)*R))*W ≤ V ∧ V ≤ weight (diskExit ((1-3*b)*R))*W := by
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum]
  have L (x:Site) (hx:x∈box ⌊b*R⌋₊) : euclideanRadius x ≤ 2*(b*R) := by
    have bound: (siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    exact (euclideanRadius_le_two_siteRadius _).trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  have h (x:Site) (hx:x∈box ⌊b*R⌋₊):
      weight (diskExit ((1+3*b)*R)) ≤ prob x R ∧ prob x R ≤ weight (diskExit ((1-3*b)*R)) := by
    have lx:=L x hx
    have br:3*b ≤ 1:=by linarith
    have cost:=mul_le_mul_of_nonneg_right br rp.le
    have deep:euclideanRadius x+1 ≤ R:=by linarith only [big,lx,cost]
    have p:=real_pivotal_sandwich deep
    refine ⟨le_trans (weight_mono ?_) p.1,le_trans p.2 (weight_mono ?_)⟩
    · intro v hv
      change R+euclideanRadius x ≤ euclideanRadius v
      nlinarith only [lx,show (1+3*b)*R ≤ euclideanRadius v from hv,mul_pos bp rp]
    intro v hv
    change (1-3*b)*R ≤ euclideanRadius v
    nlinarith only [lx,big,show R-euclideanRadius x-1 ≤ euclideanRadius v from hv]
  constructor
  · apply Finset.sum_le_sum
    intro x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h x hx).1 (hat_mem bp _).1
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_comm (weight _)]
  exact mul_le_mul_of_nonneg_left (h x hx).2 (hat_mem bp _).1

/-- The probability in the conclusion is the literal single-site arm
to the original physical square, not merely a comparable proxy. -/
theorem square_amplitude_from_expected_pivotal {T:ℝ→Set Site} {C d:ℝ}
    (disk:DiskInput T C d) (gps:ProbeConvergence) :
    ∃c:ℝ,0<c ∧ Sharp fourArm c := by
  let g (R:ℝ):=fourArm R*R^(5/4:ℝ)
  let l:ℝ:=d/(2:ℝ)^(5/4:ℝ)/2
  have dp:=disk.positive
  have lp:0<l:=by dsimp only [l];positivity
  have bounds:∀ᶠ R in atTop,g R∈Icc l (d+1) := by
    filter_upwards [disk.control,eventually_ge_atTop (1:ℝ)] with R h rp
    simpa only [g,l,Set.mem_Icc,fourArm_eq rp] using h.2
  obtain ⟨c,range,lim⟩:=PivotalCalibration.of_convergent_probes dp lp bounds (by
    intro ε ep
    obtain ⟨b,bp,small,below,above⟩:=choose_probe (d:=d) ep
    obtain ⟨a,ma⟩:=gps b bp small
    have hvol:=volume_limit bp
    have vp:0<(4/3:ℝ)*b^2:=by positivity
    let m (R:ℝ):=firstMoment b R bp/bumpVolume b R bp
    refine ⟨m,a/(4/3*b^2),ma.div hvol vp.ne',?_⟩
    have pos:0<1+3*b:=by positivity
    have pos':0<1-3*b:=by linarith
    have low:=disk.center.dilate pos
    have high:=disk.center.dilate pos'
    have dil:Tendsto (fun R:ℝ=>b*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ),bounds,hvol.eventually (eventually_gt_nhds vp),
      dil.eventually (eventually_ge_atTop (1:ℝ)),Metric.tendsto_nhds.mp low (ε/2) (half_pos ep),
      Metric.tendsto_nhds.mp high (ε/2) (half_pos ep)] with R rp bd vol big nearlo nearhi
    rw [Real.dist_eq] at nearlo nearhi
    have lownear: |weight (diskExit ((1+3*b)*R))*R^(5/4:ℝ)-d|<ε :=
      (abs_sub_le _ (d/(1+3*b)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearlo below).trans_eq (add_halves ε))
    have highnear: |weight (diskExit ((1-3*b)*R))*R^(5/4:ℝ)-d|<ε :=
      (abs_sub_le _ (d/(1-3*b)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearhi above).trans_eq (add_halves ε))
    let W:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)
    let V:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R
    have Wp:0<W:=by have h:0*(R^2)<W:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp (show 0<W/R^2 from vol);simpa only [zero_mul] using h
    have gp:=lp.trans_le bd.1
    have power:=rpow_pos_of_pos rp (5/4:ℝ)
    have arm:0<fourArm R:=pos_of_mul_pos_left (show 0<fourArm R*R^(5/4:ℝ) from gp) power.le
    have eq: g R*m R=V/W*R^(5/4:ℝ) := by
      change fourArm R*R^(5/4:ℝ)*(V/(R^2*fourArm R)/(W/R^2))=_
      field_simp [arm.ne',Wp.ne',rp.ne']
    obtain ⟨hh,jj⟩:=weighted_sandwich bp small rp big
    have lower:weight (diskExit ((1+3*b)*R)) ≤ V/W:=(le_div_iff₀ Wp).mpr hh
    have upper:V/W ≤ weight (diskExit ((1-3*b)*R)) :=(div_le_iff₀ Wp).mpr jj
    rw [eq,abs_lt]
    exact ⟨by linarith only [(abs_lt.mp lownear).1,mul_le_mul_of_nonneg_right lower power.le],
      by linarith only [(abs_lt.mp highnear).2,mul_le_mul_of_nonneg_right upper power.le]⟩)
  exact ⟨c,lp.trans_le range.1,lim⟩

#print axioms weighted_sandwich
#print axioms square_amplitude_from_expected_pivotal
end KiwiLean.R404.Triangular.PivotalTest

/-! A literal finite point measure of an arbitrary dependent pivotal mask.
Every expected observable is the weighted sum of its one-point pivotal
probabilities. The input events may depend on the *whole* configuration.
The number of possible sites, physical locations, and deterministic
mesh normalization can all vary with the index. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators


/-! Raw weak convergence and a bounded local second moment of the
actual GPS Eq. (4.2) suffice to transfer the centered sharp disk
asymptotic to the original square. No scalar expectation convergence
or calibrated square amplitude is part of the stochastic input. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory Function Metric
open scoped ENNReal NNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock GPSBump
local instance : MeasurableSpace (FiniteMeasure ℂ):=borel _
local instance : BorelSpace (FiniteMeasure ℂ):=⟨rfl⟩

/-- At coarse meshes the measure can be defined to be zero: the
theorem and the literature prior both quantify only η→0. -/
def faceSites (R:ℝ):Finset Site:=if 2 ≤ R then (finite_euclideanDisk (R/2)).toFinset else ∅
def atomScale (R:ℝ):ℝ≥0 := ⟨(R^2*fourArm R)⁻¹,inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (weight_nonneg _))⟩
def siteProb : ProbabilityMeasure Config := ⟨siteLaw critical,inferInstance⟩
def law (R:ℝ):ProbabilityMeasure (FiniteMeasure ℂ):=
  siteProb.map (pivots (faceSites R) (atomScale R) (mesh R) (fun x=>important x R))

theorem measurable_important {R:ℝ} {x:Site} (hx:x∈faceSites R):MeasurableSet (important x R) := by
  by_cases big:2 ≤ R
  · have near:euclideanRadius x<R/2:=by simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hx
    have deep:euclideanRadius x+1 ≤ R:=by linarith
    have nonneg:0≤euclideanRadius x:=norm_nonneg _
    have bound:0≤R+euclideanRadius x:=by linarith
    rw [important,circle_first_contact deep]
    exact (measurable_alternating bound (disk_bounds x R).1).preimage (measurePreserving_shiftConfig critical x).measurable
  simp [faceSites,big] at hx

/-- GPS (2013), Thm 4.3 on the fixed annulus 1/2≤|z|≤1 and Lemma
4.5 on the single fixed interior ball B(0,3/8). This does not assume
convergence of any expected observable or any shape ratio. -/
structure FixedAnnularGPS : Prop where
  weak : ∃v:ProbabilityMeasure (FiniteMeasure ℂ),Tendsto law atTop (𝓝 v)
  second : ∃C:ℝ,0≤C ∧ ∀ᶠ R:ℝ in atTop,
    Second (law R:Measure (FiniteMeasure ℂ)) (fun μ=>(μ:Measure ℂ).real (ball 0 (3/8:ℝ))) C

theorem expectation_from_fixed_annulus (gps:FixedAnnularGPS):ProbeConvergence := by
  intro b bp small
  obtain ⟨v,weak⟩:=gps.weak
  obtain ⟨C,c0,second⟩:=gps.second
  have supp:∀z∉ball (0:ℂ) (3/8:ℝ),bump b bp z=0 := by
    intro z h
    rw [Metric.mem_ball,dist_zero_right] at h
    apply bump_zero_of_far bp
    linarith only [not_lt.mp h,small]
  have S:=GPSBump.weighted_sum_limit (fun _:ℝ=>siteProb) faceSites atomScale mesh (fun R x=>important x R)
    (fun _ _ h=>measurable_important h) weak isOpen_ball.measurableSet (bump b bp)
    (fun z=>(hat_mem bp z).1) (fun z=>(hat_mem bp z).2) supp c0 second
  refine ⟨_,S.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R big
  have rp:0<R:=by linarith
  have sub:box ⌊b*R⌋₊⊆faceSites R := by
    intro x hx
    have cut:(siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    have smallR: 2*b<1/2:=by linarith
    have inside:euclideanRadius x < R/2 := by
      nlinarith only [euclideanRadius_le_two_siteRadius x,cut,mul_lt_mul_of_pos_right smallR rp]
    simpa only [faceSites,ite_eq_left big,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using inside
  have equal:(∑x∈box ⌊b*R⌋₊,prob x R*bump b bp (mesh R x))=
      ∑x∈faceSites R,prob x R*bump b bp (mesh R x) :=
    Finset.sum_subset sub (fun x _ hx=>by rw [sample_off bp rp hx,mul_zero])
  change (R^2*fourArm R)⁻¹*(∑x∈faceSites R,prob x R*bump b bp (mesh R x))=_
  rw [←equal,firstMoment,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem square_amplitude_from_raw_gps {T:ℝ→Set Site} {C d:ℝ}
    (disk:DiskInput T C d) (gps:FixedAnnularGPS) : ∃c:ℝ,0<c ∧ Sharp fourArm c :=
  square_amplitude_from_expected_pivotal disk (expectation_from_fixed_annulus gps)

#print axioms measurable_important
#print axioms expectation_from_fixed_annulus
#print axioms square_amplitude_from_raw_gps
end KiwiLean.R404.Triangular.PivotalTest

/-! The two-sided uncolored driving law for the *actual* fixed-annulus
pivotal measure of GPS, Eq. (4.2). The disk arm prior and the raw fixed
annulus weak/moment input supply the square normalization; there is no
extra shape ratio, marked measure, intensity convergence, or condition
on unrelated sites. The initial critical field and both directional
clocks are the explicit physical extension. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory Function Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock GPSBump GPSMarks
local instance : MeasurableSpace (FiniteMeasure ℂ):=borel _
local instance : BorelSpace (FiniteMeasure ℂ):=⟨rfl⟩

def annulusMask (R : ℝ) (i : Site) : Set Config := if i∈faceSites R then important i R else ∅
theorem annulus_measurable (R : ℝ) (i : Site) : MeasurableSet (annulusMask R i) := by
  by_cases hi : i∈faceSites R
  · simpa only [annulusMask,ite_eq_left hi] using (measurable_important hi)
  · simp [annulusMask,hi]
theorem mask_atoms (R : ℝ) : pivots (faceSites R) (atomScale R) (mesh R) (annulusMask R) =
    pivots (faceSites R) (atomScale R) (mesh R) (fun x => important x R) := by
  funext w
  apply congrArg (selectAtoms (faceSites R) (atomScale R) (mesh R))
  funext i
  simp [siteBits,annulusMask,i.property]

def signedAnnulus (R T : ℝ) (hT : 0≤T) (φ ψ : ℂ →ᵇ ℝ) :=
  let q := activatedBias (atomScale R).val T (atomScale R).property hT
  signedLaplace (faceSites R) (pulse (annulusMask R) q (mesh R) φ) (pulse (annulusMask R) q (mesh R) ψ)

/-- Along EVERY real mesh sequence, including arbitrary coarse starting
prefixes, and for EVERY physical time window and pair of spatial tests. -/
theorem signed_annulus_driver {D : ℝ → Set Site} {C d : ℝ}
    (disk : DiskInput D C d) (gps : FixedAnnularGPS) :
    ∃ ν : ProbabilityMeasure (FiniteMeasure ℂ), Tendsto law atTop (𝓝 ν) ∧
      ∀ (T : ℝ) (hT : 0≤T) (φ ψ : ℂ →ᵇ ℝ) (nf : ∀z,0≤φ z) (ng : ∀z,0≤ψ z)
        (R : ℕ → ℝ), Tendsto R atTop atTop →
        Tendsto (fun n => signedAnnulus (R n) T hT φ ψ) atTop
          (𝓝 (∫ m, Real.exp (-(T*evaluate (deficit φ nf+deficit ψ ng) m)) ∂(ν:Measure (FiniteMeasure ℂ)))) := by
  obtain ⟨ν,weak⟩ := gps.weak
  obtain ⟨a,pos,sharp⟩ := square_amplitude_from_raw_gps disk gps
  obtain ⟨good,small⟩ := GPSPoisson.sharp_rate pos sharp
  obtain ⟨lo,hlo⟩ := eventually_atTop.1 good
  refine ⟨ν,weak,?_⟩
  intro T hT φ ψ nf ng R inf
  let X n := max (R n) lo
  have same : X=ᶠ[atTop] R := (inf.eventually_ge_atTop lo).mono (fun n h => max_eq_left h)
  have fine : Tendsto X atTop atTop := inf.congr' same.symm
  have w : Tendsto (fun n => criticalFieldLaw.map
      (pivots (faceSites (X n)) (atomScale (X n)) (mesh (X n)) (annulusMask (X n)))) atTop (𝓝 ν) := by
    apply (weak.comp fine).congr
    intro n
    rw [mask_atoms]
    rfl
  have L := signed_unmarked_driver (fun n => faceSites (X n)) (fun n => atomScale (X n))
    (fun n => NNReal.coe_pos.mp (hlo (X n) (le_max_right _ _))) (small.comp fine) hT
    (fun n => mesh (X n)) (fun n => annulusMask (X n)) (fun _ _ => annulus_measurable _ _) ν w φ ψ nf ng
  refine L.congr' ?_
  filter_upwards [same] with n hn
  change signedAnnulus (X n) T hT φ ψ=signedAnnulus (R n) T hT φ ψ
  rw [hn]

#print axioms signed_annulus_driver
end KiwiLean.R404.Triangular.PivotalTest

