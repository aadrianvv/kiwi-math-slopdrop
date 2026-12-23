import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A genuine antipodal extension of a Lipschitz half-path. Both the
round variation and the physical variation after any even-metric
realization are exactly doubled, not merely bounded in one direction. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set
open scoped ENNReal
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace Y]

def alternating {p : ℝ} (hp : 0<p) (v : ℝ→E) (t : ℝ) : E :=
  ((-1:ℝ)^toIcoDiv hp 0 t) • v (toIcoMod hp 0 t)

theorem alternating_anti {p : ℝ} (hp : 0<p) (v : ℝ→E) : Function.Antiperiodic (alternating hp v) p := by
  intro t
  simp [alternating,toIcoDiv_add_right,toIcoMod_add_right,zpow_add₀]

private theorem half_open {p : ℝ} (hp : 0<p) (v : ℝ→E) {x : ℝ} (hx : x∈Ico 0 p) :
    alternating hp v x=v x := by
  have H : x∈Ico 0 (0+p) := by simpa using hx
  have Q : toIcoDiv hp 0 x=0 := (toIcoDiv_eq_iff hp).mpr (by simpa using H)
  simp [alternating,Q,(toIcoMod_eq_self hp).mpr H]

theorem alternating_first {p : ℝ} (hp : 0<p) (v : ℝ→E) (hv : v p= -v 0) :
    EqOn (alternating hp v) v (Icc 0 p) := by
  intro x hx
  rcases hx.2.lt_or_eq with h|rfl
  · exact half_open hp v ⟨hx.1,h⟩
  · have H := alternating_anti hp v 0
    rw [zero_add,half_open hp v ⟨le_rfl,hp⟩,←hv] at H
    exact H

theorem alternating_second {p : ℝ} (hp : 0<p) (v : ℝ→E) (hv : v p= -v 0) :
    EqOn (alternating hp v) (fun x ↦ -v (x-p)) (Icc p (2*p)) := by
  intro x hx
  have T : x-p∈Icc 0 p := ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  have H := alternating_anti hp v (x-p)
  rw [sub_add_cancel,alternating_first hp v hv T] at H
  exact H

theorem alternating_unit {p : ℝ} (hp : 0<p) (v : ℝ→E) (hu : ∀x∈Icc 0 p,‖v x‖=1) (t : ℝ) :
    ‖alternating hp v t‖=1 := by
  have m := toIcoMod_mem_Ico' hp t
  rw [alternating,norm_smul,hu _ ⟨m.1,m.2.le⟩,mul_one]
  simp [Real.norm_eq_abs,abs_zpow]

theorem alternating_lip {p : ℝ} (hp : 0<p) (v : ℝ→E) (hv : v p= -v 0) {K : ℝ≥0}
    (hK : LipschitzOnWith K v (Icc 0 p)) : LipschitzOnWith K (alternating hp v) (Icc 0 (2*p)) := by
  let f := alternating hp v
  have left {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤p) : dist (f x) (f y)≤(K:ℝ)*(y-x) := by
    have X : x∈Icc 0 p := ⟨hx,hxy.trans hy⟩
    have Y : y∈Icc 0 p := ⟨hx.trans hxy,hy⟩
    rw [show f x=v x from alternating_first hp v hv X,show f y=v y from alternating_first hp v hv Y]
    simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub] using hK.dist_le_mul x X y Y
  have right {x y : ℝ} (hx : p≤x) (hxy : x≤y) (hy : y≤2*p) :
      dist (f x) (f y)≤(K:ℝ)*(y-x) := by
    have X : x∈Icc p (2*p) := ⟨hx,hxy.trans hy⟩
    have Y : y∈Icc p (2*p) := ⟨hx.trans hxy,hy⟩
    rw [show f x= -v (x-p) from alternating_second hp v hv X,show f y= -v (y-p) from alternating_second hp v hv Y,dist_neg_neg]
    have X' : x-p∈Icc 0 p := ⟨by linarith,by linarith [X.2]⟩
    have Y' : y-p∈Icc 0 p := ⟨by linarith,by linarith⟩
    simpa [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub] using hK.dist_le_mul (x-p) X' (y-p) Y'
  have inc {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤2*p) : dist (f x) (f y)≤(K:ℝ)*(y-x) := by
    by_cases Y : y≤p
    · exact left hx hxy Y
    by_cases X : p≤x
    · exact right X hxy hy
    have L := left hx (le_of_not_ge X) le_rfl
    have R := right le_rfl (le_of_not_ge Y) hy
    have H := dist_triangle (f x) (f p) (f y)
    linarith only [L,R,H]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rcases le_total x y with h|h
  · simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using inc hx.1 h hy.2
  · rw [dist_comm,dist_comm x y]
    simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using inc hy.1 h hx.2

/-- This covers in particular the actual norm-length of the radial
antipodal extension; the physical realization P need not preserve
the round norm and is not presumed to be smooth. -/
theorem alternating_variation {p : ℝ} (hp : 0<p) (v : ℝ→E) (hv : v p= -v 0) (P : E→Y)
    (even : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y)) :
    eVariationOn (P ∘ alternating hp v) (Icc 0 (2*p))=2*eVariationOn (P∘v) (Icc 0 p) := by
  let f := P ∘ alternating hp v
  have A : eVariationOn f (Icc 0 p)=eVariationOn (P∘v) (Icc 0 p) :=
    eVariationOn.congr (alternating_first hp v hv).comp_left
  let d (t : ℝ) := t-p
  have M : MonotoneOn d (Icc p (2*p)) := fun _ _ _ _ h ↦ sub_le_sub_right h _
  have P2 : p≤2*p := by linarith
  have im : d '' Icc p (2*p)=Icc 0 p := by
    rw [(show ContinuousOn d (Icc p (2*p)) by unfold d;fun_prop).image_Icc_of_monotoneOn P2 M]
    dsimp [d];congr 1 <;>ring
  have B : eVariationOn f (Icc p (2*p))=eVariationOn (P∘v) (Icc 0 p) := by
    rw [eVariationOn.congr (show EqOn f ((fun t ↦ P (-v t)) ∘ d) (Icc p (2*p)) from (alternating_second hp v hv).comp_left),
      eVariationOn.comp_eq_of_monotoneOn _ _ M,im]
    unfold eVariationOn
    simp only [Function.comp_apply,even]
  have C := eVariationOn.Icc_add_Icc f (s:=univ) hp.le P2 (mem_univ p)
  simp only [univ_inter] at C
  rw [←C,A,B,two_mul]

#print axioms alternating_lip
#print axioms alternating_variation
end
end KiwiLean.S0002.Arclength
