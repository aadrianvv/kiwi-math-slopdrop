import KiwiLean.R404.Dec23GPSFixedGridKeep

/-! The grid's assignment boundaries may be shifted independently of all
the prescribed outer circles. Their centers and radii therefore remain
fixed while a single regular translation is chosen after all unmarked
pivotal-measure laws have been fixed. -/
noncomputable section
open Real Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSLocal.Absolute
open KiwiLean.R398.Arm

def shiftedGrid (e:ℝ) (δ z:ℂ):ℂ:=gridPoint (e/128) (cell (e/128) (z-δ))
def shiftedOffset (e R:ℝ) (δ:ℂ) (i:Site):ℂ:=center i - R • shiftedGrid e δ (atMesh R i)

theorem shifted_error {e:ℝ} (ep:0<e) {δ:ℂ} (small:‖δ‖≤e/128) (z:ℂ): ‖z-shiftedGrid e δ z‖≤e/32:=by
  let y:=shiftedGrid e δ z
  have E:z-y=δ+((z-δ)-y):=by abel
  rw [show z-shiftedGrid e δ z=z-y from rfl,E]
  exact (norm_add_le _ _).trans (by have G:=grid_error (show 0<e/128 by positivity) (z-δ)
                                    change ‖(z-δ)-y‖≤2*(e/128) at G;linarith only [small,G,ep])
theorem shifted_mesh_error {e R:ℝ} (ep:0<e) (rp:0<R) {δ:ℂ} (small:‖δ‖≤e/128) (i:Site):
    ‖shiftedOffset e R δ i‖≤e*R/32:=by
  have eq:shiftedOffset e R δ i=R • (atMesh R i-shiftedGrid e δ (atMesh R i)):=by
    simp [shiftedOffset,smul_sub,atMesh,rp.ne']
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  exact (mul_le_mul_of_nonneg_left (shifted_error ep small _) rp.le).trans_eq (by ring)

def shiftedKeep (e R:ℝ) (δ:ℂ) (w:Config):Set Site:={i|
  if 0<e ∧ 0<R ∧ 64≤e*R ∧ ‖δ‖≤e/128 then w∈important i (shiftedOffset e R δ i) (e*R/4) else False}

theorem shiftedKeep_measurable (e R:ℝ) (δ:ℂ) (i:Site):MeasurableSet {w:Config|i∈shiftedKeep e R δ w}:=by
  by_cases g:0<e ∧ 0<R ∧ 64≤e*R ∧ ‖δ‖≤e/128
  · have sh:=shifted_mesh_error g.1 g.2.1 g.2.2.2 i
    have d:‖shiftedOffset e R δ i‖+1≤e*R/4:=by linarith only [sh,g.2.2.1]
    have eq:{w:Config|i∈shiftedKeep e R δ w}=important i (shiftedOffset e R δ i) (e*R/4):=by
      ext w;change (if 0<e ∧ 0<R ∧ 64≤e*R ∧ ‖δ‖≤e/128 then _ else False) ↔ _;rw [ite_eq_left g]
    rw [eq];exact measurable_important d
  · have eq:{w:Config|i∈shiftedKeep e R δ w}=∅:=by ext w;simp [shiftedKeep,g]
    rw [eq];exact MeasurableSet.empty

theorem shifted_retention {e:ℝ} (ep:0<e) {δ:ℂ} (small:‖δ‖≤e/128):
    ∀ᶠ R:ℝ in atTop,∀i w,
    (physicalArms i (max 1 ⌊e*R⌋₊) w→i∈shiftedKeep e R δ w) ∧ (i∈shiftedKeep e R δ w→physicalArms i ⌊e*R/32⌋₊ w):=by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (64/e)] with R rp ll i w
  have mesh:64≤e*R:=by rw [mul_comm];exact (div_le_iff₀ ep).mp ll
  have ph:=shifted_mesh_error ep rp small i
  have low:(⌊e*R/32⌋₊:ℝ)≤e*R/32:=Nat.floor_le (by positivity)
  have one:1≤⌊e*R/32⌋₊:=Nat.le_floor (by norm_num;linarith only [mesh])
  have endp:e*R<(⌊e*R⌋₊:ℝ)+1:=Nat.lt_floor_add_one _
  have M:(⌊e*R⌋₊:ℝ)≤(max 1 ⌊e*R⌋₊:ℕ):=by exact_mod_cast (le_max_right 1 ⌊e*R⌋₊)
  have H:=local_sandwich (i:=i) (d:=shiftedOffset e R δ i) (v:=e*R/4) (t:=max 1 ⌊e*R⌋₊)
    (by linarith only [mesh,ph]) one (by linarith only [mesh,ph,low]) (by linarith only [ph,mesh,M,endp])
  have k:i∈shiftedKeep e R δ w ↔ w∈important i (shiftedOffset e R δ i) (e*R/4):=by
    change (if 0<e ∧ 0<R ∧ 64≤e*R ∧ ‖δ‖≤e/128 then _ else False) ↔ _
    rw [ite_eq_left (show 0<e ∧ 0<R ∧ 64≤e*R ∧ ‖δ‖≤e/128 from ⟨ep,rp,mesh,small⟩)]
  exact ⟨fun arm=>k.mpr (H.1 arm),fun hit=>H.2 (k.mp hit)⟩

#print axioms shifted_retention
end KiwiLean.R404.Triangular.GPSLocal.Absolute
