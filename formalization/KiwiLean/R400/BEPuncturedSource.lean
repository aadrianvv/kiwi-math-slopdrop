import KiwiLean.R400.BERegularSurjective
import KiwiLean.R400.BESymmetricTile

/-!
# Transport the doubled tile from the exterior slit to the punctured disk

The two deleted points in the disk are exactly the inverse images of
the end at infinity and the finite end. All inverse formulas and the
reflection symmetry hold on the original punctured domain.
-/

namespace KiwiLean.R400.BEPuncturedSource

open Set Metric Complex Function
open BEWallReflection ReflectedSlit UpperExtremal BERegularSurjective BESymmetricTile
open scoped ComplexConjugate

noncomputable section

def disk (μ : ℝ) : Set ℂ := {z | ‖z‖ < 1 ∧ z ≠ -(μ:ℂ) ∧ z ≠ (μ:ℂ)}

def old (μ : ℝ) : ℂ → ℂ := halfTurn ∘ regularCoordinate μ

def undoOld (μ : ℝ) : ℂ → ℂ := undoRegular μ ∘ halfTurn

theorem disk_open (μ : ℝ) : IsOpen (disk μ) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_ne_fun continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))

theorem disk_conj (μ : ℝ) : MapsTo conj (disk μ) (disk μ) := by
  intro z hz
  refine ⟨by rw [norm_conj]; exact hz.1, ?_, ?_⟩
  · intro e; exact hz.2.1 (by simpa using congrArg conj e)
  · intro e; exact hz.2.2 (by simpa using congrArg conj e)

theorem old_conj (μ : ℝ) (z : ℂ) : old μ (conj z) = conj (old μ z) := by
  simp [old, regularCoordinate, reciprocalJoukowski, sourceShift, halfTurn, map_ofNat]

variable {a : ℝ} (ha : 1 < a)

private theorem ext_ne_zero {z : ℂ} (hz : z ∈ exteriorAway a) : z ≠ 0 := by
  intro eq
  have inside := hz.1
  norm_num [eq, exteriorSlit] at inside

private theorem turn_mem {z : ℂ} (hz : z ∈ exteriorAway a) : halfTurn z ∈ doubleSlit := by
  by_cases h : z.im = 0
  · have abs : 1 < |z.re| := by
      rcases hz.1 with hne | left | right
      · exact (hne h).elim
      · exact (show 1 < -z.re by linarith).trans_le (neg_le_abs _)
      · exact right.trans_le (le_abs_self _)
    have real : z = (z.re:ℂ) := Complex.ext rfl h
    right
    apply abs_lt.mp
    have e : (halfTurn z).re = -(z.re)⁻¹ := by
      calc
        _ = (halfTurn (z.re:ℂ)).re := congrArg (Complex.re ∘ halfTurn) real
        _ = _ := by simp [halfTurn]
    rw [e, abs_neg, abs_inv]
    exact inv_lt_one_of_one_lt₀ abs
  · left
    rw [halfTurn_im]
    exact div_ne_zero h (Complex.normSq_pos.mpr (ext_ne_zero hz)).ne'

private theorem twice (z : ℂ) : halfTurn (halfTurn z) = z := by simp [halfTurn]

include ha

theorem nonmarks {z : ℂ} (hz : z ∈ disk (coveringParameter a)) :
    regularCoordinate (coveringParameter a) z ≠ 0 ∧
    regularCoordinate (coveringParameter a) z ≠ positiveMark (coveringParameter a) := by
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  have inside : (coveringParameter a : ℂ) ∈ unitDisk := by
    change ‖(coveringParameter a : ℂ)‖ < 1
    rwa [norm_real, Real.norm_eq_abs, abs_of_pos pos]
  have neg : -(coveringParameter a : ℂ) ∈ unitDisk := by
    change ‖-(coveringParameter a : ℂ)‖ < 1
    rw [norm_neg]
    exact inside
  have inj := regularCoordinate_injOn pos.le small
  exact ⟨fun e => hz.2.1 (inj hz.1 neg (e.trans (regularCoordinate_neg_mark _).symm)),
    fun e => hz.2.2 (inj hz.1 inside e)⟩

theorem old_maps : MapsTo (old (coveringParameter a)) (disk (coveringParameter a))
    (exteriorAway a) := by
  intro z hz
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  obtain ⟨nz, other⟩ := nonmarks ha hz
  rw [positiveMark_coveringParameter ha] at other
  exact halfTurn_mem_exteriorAway (regularCoordinate_mapsTo pos.le small hz.1) nz other

theorem undoOld_cont : ContinuousOn (undoOld (coveringParameter a)) (exteriorAway a) := by
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  have ct : ContinuousOn halfTurn (exteriorAway a) :=
    (continuousOn_id.inv₀ (fun _ hz => ext_ne_zero hz)).neg
  exact (undoRegular_cont pos.le small).comp ct (fun _ hz => turn_mem hz)

theorem old_undo {w : ℂ} (hw : w ∈ exteriorAway a) :
    old (coveringParameter a) (undoOld (coveringParameter a) w) = w := by
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  have h := (regular_bij pos.le small).invOn_invFunOn.2 (turn_mem hw)
  exact (congrArg halfTurn h).trans (twice w)

theorem undo_old {z : ℂ} (hz : z ∈ disk (coveringParameter a)) :
    undoOld (coveringParameter a) (old (coveringParameter a) z) = z := by
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  rw [undoOld, old, comp_apply, comp_apply, twice]
  exact (regular_bij pos.le small).invOn_invFunOn.1 hz.1

theorem undoOld_maps : MapsTo (undoOld (coveringParameter a)) (exteriorAway a)
    (disk (coveringParameter a)) := by
  intro w hw
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  have maps := (regular_bij pos.le small).surjOn.mapsTo_invFunOn (turn_mem hw)
  have oldValue := old_undo ha hw
  refine ⟨maps, ?_, ?_⟩
  · intro e
    rw [e, old, comp_apply, regularCoordinate_neg_mark] at oldValue
    exact ext_ne_zero hw (by simpa [halfTurn] using oldValue.symm)
  · intro e
    rw [e, old, comp_apply, ← positiveMark, positiveMark_coveringParameter ha] at oldValue
    apply hw.2
    simpa [halfTurn] using oldValue.symm

theorem undoOld_conj {w : ℂ} (hw : w ∈ exteriorAway a) :
    undoOld (coveringParameter a) (conj w) = conj (undoOld (coveringParameter a) w) := by
  have eq := undo_old ha (disk_conj _ (undoOld_maps ha hw))
  rwa [old_conj, old_undo ha hw] at eq

theorem transport {F G h : ℂ → ℂ} (coord : Coordinates (exteriorAway a) F G)
    (identity : ∀ z ∈ disk (coveringParameter a), h z = F (old (coveringParameter a) z)) :
    Coordinates (disk (coveringParameter a)) h (undoOld (coveringParameter a) ∘ G) := by
  refine ⟨disk_conj _, ?_, (undoOld_cont ha).comp coord.cont coord.maps,
    (undoOld_maps ha).comp coord.maps, ?_, ?_, ?_⟩
  · intro z hz
    rw [identity _ (disk_conj _ hz), identity _ hz, old_conj, coord.symmetric _ (old_maps ha hz)]
  · intro w hw
    have mem := coord.maps ((tile_iff _).mpr (Or.inr hw))
    rw [comp_apply, ← undoOld_conj ha mem, coord.wall _ hw]
  · intro w hw
    rw [comp_apply, identity _ (undoOld_maps ha (coord.maps hw)), old_undo ha (coord.maps hw)]
    exact coord.value w hw
  · intro z hz
    obtain ⟨w, hw, e⟩ := coord.exhaust _ (old_maps ha hz)
    refine ⟨w, hw, ?_⟩
    rcases e with eq | eq
    · left
      exact (undo_old ha hz).symm.trans (congrArg _ eq)
    · right
      exact (undo_old ha hz).symm.trans ((congrArg _ eq).trans (undoOld_conj ha (coord.maps hw)))

end
end KiwiLean.R400.BEPuncturedSource
