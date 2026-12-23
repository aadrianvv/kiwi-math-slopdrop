import KiwiLean.R404.Dec23GPSAbsoluteAnnuli

/-! Explicit GPS retention field from fixed macroscopic annuli. A mesh site
is assigned by the half-open cell of its actual equilateral center. Both cell
boundaries and the corresponding outer circle are fixed in the embedding as
the positive real mesh varies. There is no assumption of "pivotal fields
around moving centers converge". The common cutoff omits no originally
ε-important site and retains only ε/32-important sites. -/
noncomputable section
open Real Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSLocal.Absolute
open KiwiLean.R398.Arm

def cell (d:ℝ) (u:ℂ):Site:=(⌊u.re/d⌋,⌊u.im/d⌋)
def gridPoint (d:ℝ) (i:Site):ℂ:=⟨d*(i.1:ℝ),d*(i.2:ℝ)⟩
def atMesh (R:ℝ) (x:Site):ℂ:=R⁻¹ • center x
def phase (e R:ℝ) (x:Site):ℂ:=R • gridPoint (e/64) (cell (e/64) (atMesh R x))
def offset (e R:ℝ) (x:Site):ℂ:=center x-phase e R x

private theorem abs_round {d:ℝ} (dp:0<d) (u:ℝ): |u-d*(⌊u/d⌋:ℝ)|≤d:=by
  have a:= (le_div_iff₀ dp).mp (Int.floor_le (u/d))
  have b:= (div_lt_iff₀ dp).mp (Int.lt_floor_add_one (u/d))
  rw [abs_of_nonneg (by linarith only [a]:0≤u-d*(⌊u/d⌋:ℝ))]
  linarith only [b]

theorem grid_error {d:ℝ} (dp:0<d) (u:ℂ): ‖u-gridPoint d (cell d u)‖≤2*d:=by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |u.re-d*(⌊u.re/d⌋:ℝ)|+|u.im-d*(⌊u.im/d⌋:ℝ)|≤2*d
  exact (add_le_add (abs_round dp _) (abs_round dp _)).trans_eq (two_mul d).symm

theorem phase_error {e R:ℝ} (ep:0<e) (rp:0<R) (x:Site): ‖offset e R x‖≤e*R/32:=by
  have E:offset e R x=R • (atMesh R x-gridPoint (e/64) (cell (e/64) (atMesh R x))):=by
    simp [offset,phase,atMesh,smul_sub,rp.ne']
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  exact (mul_le_mul_of_nonneg_left (grid_error (show 0<e/64 by positivity) (atMesh R x)) rp.le).trans_eq (by ring)

/-- Outside the cofinal valid range an empty mask defines a measurable
field. No positivity or convergence at those meshes is asserted. -/
def keep (e R:ℝ) (w:Config):Set Site:={x|if 0<e ∧ 0<R ∧ 64≤e*R then w∈important x (offset e R x) (e*R/4) else False}

theorem keep_measurable (e R:ℝ) (i:Site) :MeasurableSet {w:Config|i∈keep e R w}:=by
  by_cases g:0<e ∧ 0<R ∧ 64≤e*R
  · have sh:=phase_error g.1 g.2.1 i
    have d:‖offset e R i‖+1≤e*R/4:=by linarith only [sh,g.2.2]
    have eq:{w:Config|i∈keep e R w}=important i (offset e R i) (e*R/4):=by
      ext w;change (if 0<e ∧ 0<R ∧ 64≤e*R then _ else False) ↔ _;rw [ite_eq_left g]
    rw [eq];exact measurable_important d
  · have eq:{w:Config|i∈keep e R w}=∅:=by ext w;simp [keep,g]
    rw [eq];exact MeasurableSet.empty

theorem keep_at_mesh {e R:ℝ} (ep:0<e) (rp:0<R) (mesh:64≤e*R) (i:Site) (w:Config):
    (physicalArms i (max 1 ⌊e*R⌋₊) w→i∈keep e R w) ∧ (i∈keep e R w→physicalArms i ⌊e*R/32⌋₊ w):=by
  have ph:=phase_error ep rp i
  have small:(⌊e*R/32⌋₊:ℝ)≤e*R/32:=Nat.floor_le (by positivity)
  have one:1≤⌊e*R/32⌋₊:=Nat.le_floor (by norm_num;linarith only [mesh])
  have endp:e*R<(⌊e*R⌋₊:ℝ)+1:=Nat.lt_floor_add_one _
  have M:(⌊e*R⌋₊:ℝ)≤(max 1 ⌊e*R⌋₊:ℕ):=by exact_mod_cast (le_max_right 1 ⌊e*R⌋₊)
  have H:=local_sandwich (i:=i) (d:=offset e R i) (v:=e*R/4) (t:=max 1 ⌊e*R⌋₊)
    (by linarith only [mesh,ph]) one (by linarith only [mesh,ph,small]) (by linarith only [ph,mesh,M,endp])
  have k:i∈keep e R w ↔ w∈important i (offset e R i) (e*R/4):=by
    change (if 0<e ∧ 0<R ∧ 64≤e*R then _ else False) ↔ _
    rw [ite_eq_left (show 0<e ∧ 0<R ∧ 64≤e*R from ⟨ep,rp,mesh⟩)]
  exact ⟨fun arm=>k.mpr (H.1 arm),fun hit=>H.2 (k.mp hit)⟩

theorem cofinal_retention {e:ℝ} (ep:0<e):∀ᶠ R:ℝ in atTop,∀i w,
    (physicalArms i (max 1 ⌊e*R⌋₊) w→i∈keep e R w) ∧ (i∈keep e R w→physicalArms i ⌊e*R/32⌋₊ w):=by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (64/e)] with R rp large i w
  exact keep_at_mesh ep rp (by rw [mul_comm];exact (div_le_iff₀ ep).mp large) i w

#print axioms keep_measurable
#print axioms cofinal_retention
end KiwiLean.R404.Triangular.GPSLocal.Absolute
