import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Literal distance induced by any actual norm on a separate type synonym,
and the round normalization map on the whole norm-unit sphere. This keeps
both Euclidean and physical metric instances unambiguous in path-variation
theorems. -/
namespace KiwiLean.S0002.GaugeMetric
noncomputable section
open Real Set NormedSpace
open scoped ENNReal NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Same additive vector space, genuinely different metric. -/
def Space (_N : AddGroupNorm E) := E
instance (N : AddGroupNorm E) : AddCommGroup (Space N) := inferInstanceAs (AddCommGroup E)
instance (N : AddGroupNorm E) : NormedAddCommGroup (Space N) :=
  (show AddGroupNorm (Space N) from N).toNormedAddCommGroup

def toPhysical (N : AddGroupNorm E) (x : E) : Space N := x
def toRound (N : AddGroupNorm E) (y : Space N) : E := y
omit [NormedSpace ℝ E] in
@[simp] theorem toRound_toPhysical (N : AddGroupNorm E) (x : E) : toRound N (toPhysical N x)=x := rfl
omit [NormedSpace ℝ E] in
@[simp] theorem toPhysical_toRound (N : AddGroupNorm E) (y : Space N) : toPhysical N (toRound N y)=y := rfl

omit [NormedSpace ℝ E] in
theorem physical_dist (N : AddGroupNorm E) (x y : E) : dist (toPhysical N x) (toPhysical N y)=N (x-y) := by
  rw [dist_eq_norm];rfl

omit [NormedSpace ℝ E] in
theorem toRound_lipschitz (N : AddGroupNorm E) {κ : ℝ≥0} (h : ∀x : E,‖x‖≤κ*N x) :
    LipschitzWith κ (toRound N) := by
  rw [lipschitzWith_iff_dist_le_mul];intro x y
  rw [←toPhysical_toRound N x,←toPhysical_toRound N y,physical_dist,toRound_toPhysical,toRound_toPhysical,dist_eq_norm]
  exact h _

theorem norm_normalized_difference {r : ℝ} (hr : 0<r) (x y : E) (hx : r≤‖x‖) (hy : r≤‖y‖) :
    ‖NormedSpace.normalize x-NormedSpace.normalize y‖≤(2/r)*‖x-y‖ := by
  have yp : 0<‖y‖ := hr.trans_le hy
  have idn : ‖x‖ • (NormedSpace.normalize x-NormedSpace.normalize y)=
      (x-y)+(‖y‖-‖x‖) • NormedSpace.normalize y := by
    rw [smul_sub,sub_smul,norm_smul_normalize,norm_smul_normalize];abel
  have M := norm_add_le (x-y) ((‖y‖-‖x‖) • NormedSpace.normalize y)
  rw [←idn,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),Real.norm_eq_abs,
    norm_normalize (norm_ne_zero_iff.mp yp.ne'),mul_one] at M
  have A := abs_norm_sub_norm_le y x
  rw [norm_sub_rev y x] at A
  have R := mul_le_mul_of_nonneg_right hx (norm_nonneg (NormedSpace.normalize x-NormedSpace.normalize y))
  rw [show (2/r)*‖x-y‖=(2*‖x-y‖)/r by ring]
  apply (le_div_iff₀ hr).2
  nlinarith only [M,A,R]

theorem normalize_lipschitzOn_annulus {r : ℝ} (hr : 0<r) :
    LipschitzOnWith (⟨2/r,by positivity⟩ : ℝ≥0) NormedSpace.normalize {x : E | r≤‖x‖} := by
  let K : ℝ≥0 := ⟨2/r,by positivity⟩
  change LipschitzOnWith K NormedSpace.normalize {x : E | r≤‖x‖}
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy;rw [dist_eq_norm,dist_eq_norm]
  exact norm_normalized_difference hr x y hx hy

/-- A continuous rectifiable path in the literal gauge metric, on its
unit sphere, always becomes a continuous rectifiable unit-round sphere
path. This includes curves that are not given by radial graphs a priori. -/
theorem round_projection {N : AddGroupNorm E} {κ : ℝ≥0} (low : ∀x : E,‖x‖≤κ*N x)
    {r : ℝ} (hr : 0<r) (rad : ∀x : E,N x=1 → r≤‖x‖)
    {a b : ℝ} {w : ℝ→Space N} (wc : ContinuousOn w (Icc a b))
    (wb : BoundedVariationOn w (Icc a b)) (wu : ∀t∈Icc a b,N (toRound N (w t))=1) :
    let u (t : ℝ) := NormedSpace.normalize (toRound N (w t))
    ContinuousOn u (Icc a b) ∧ BoundedVariationOn u (Icc a b) ∧ ∀t∈Icc a b,‖u t‖=1 := by
  have L := toRound_lipschitz N low
  have nz (t : ℝ) (ht : t∈Icc a b) := hr.trans_le (rad _ (wu t ht))
  have maps : MapsTo (toRound N ∘ w) (Icc a b) {x : E | r≤‖x‖} := fun t ht ↦ rad _ (wu t ht)
  let H := normalize_lipschitzOn_annulus (E:=E) hr
  refine ⟨H.continuousOn.comp (L.continuous.comp_continuousOn wc) maps,
    H.comp_boundedVariationOn maps (L.comp_boundedVariationOn wb),?_⟩
  intro t ht;exact norm_normalize (norm_ne_zero_iff.mp (nz t ht).ne')

#print axioms physical_dist
#print axioms round_projection
end
end KiwiLean.S0002.GaugeMetric
