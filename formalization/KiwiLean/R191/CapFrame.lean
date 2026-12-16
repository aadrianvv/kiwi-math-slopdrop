import KiwiLean.R191.WetComparison
import Mathlib.LinearAlgebra.AffineSpace.Matrix

/-!
# R191 lower bounds: an affine frame adapted to one cap

Fix an apex p maximizing the cut functional, and choose a largest
simplex with that apex and the other d vertices in the cutting section.
A row replacement in its barycentric matrix shows that every section
point has all its base coordinates in [-1,1].
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Set
open scoped ENNReal Matrix

namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)} {l : Ambient d →L[ℝ] ℝ} {a : ℝ} {p : Ambient d}

/-- A point below the cut projects to the section along the apex ray. -/
private theorem section_projection (hc : Convex ℝ K) (hp : p ∈ K) (ha : a < l p)
    {z : Ambient d} (hz : z ∈ K) (hz' : l z < a) :
    ∃ r : ℝ, 0 < r ∧ lineMap p z r ∈ {y | y ∈ K ∧ l y = a} := by
  let r := (l p - a) / (l p - l z)
  have he := sub_pos.mpr (hz'.trans ha)
  have hr : 0 < r := div_pos (sub_pos.mpr ha) he
  have hr' : r ≤ 1 := (div_le_one he).mpr (by linarith)
  refine ⟨r, hr, hc.lineMap_mem hp hz ⟨hr.le,hr'⟩, ?_⟩
  rw [lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h := div_mul_cancel₀ (l p - a) he.ne'
  unfold r
  linarith

/-- Since the part below the cut has positive volume, the apex and the
cutting section span the whole ambient space. -/
private theorem cap_section_span (hK : IsCompact K) (hc : Convex ℝ K) (hp : p ∈ K)
    (ha : a < l p) (hsmall : volume.real {y | y ∈ K ∧ a ≤ l y} < volume.real K) :
    affineSpan ℝ (insert p {y | y ∈ K ∧ l y = a}) = ⊤ := by
  let S := {y | y ∈ K ∧ l y = a}
  let T := affineSpan ℝ (insert p S)
  let D := {y | y ∈ K ∧ a ≤ l y}
  have hm : MeasurableSet D := hK.measurableSet.inter
    (measurableSet_le measurable_const l.measurable)
  have hvol : 0 < volume.real (K \ D) := by
    rw [measureReal_sdiff (fun _ hx => hx.1) hm hK.measure_ne_top]
    exact sub_pos.mpr hsmall
  have hsub : K \ D ⊆ T := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨r,hr,hz''⟩ := section_projection hc hp ha hz
      (not_le.mp (fun h => hz' ⟨hz,h⟩))
    have ht : p ∈ T := subset_affineSpan ℝ _ (mem_insert _ _)
    have hu : lineMap p z r ∈ T := subset_affineSpan ℝ _ (mem_insert_of_mem _ hz'')
    simpa [lineMap_lineMap_right,hr.ne'] using lineMap_mem r⁻¹ ht hu
  by_contra hn
  have hz := measure_mono_null hsub (Measure.addHaar_affineSubspace volume T hn)
  exact hvol.ne' (by simp [Measure.real_def,hz])

/-- Reindex an affine subbasis with its unique off-section point first. -/
private theorem initial_cap_frame (hK : IsCompact K) (hc : Convex ℝ K) (hp : p ∈ K)
    (ha : a < l p) (hsmall : volume.real {y | y ∈ K ∧ a ≤ l y} < volume.real K) :
    ∃ b : AffineBasis (Option (Fin d)) ℝ (Ambient d), b none = p ∧
      ∀ i, b (some i) ∈ K ∧ l (b (some i)) = a := by
  obtain ⟨S,hS,b,hb⟩ := AffineBasis.exists_affine_subbasis (cap_section_span hK hc hp ha hsmall)
  have hs (i : S) : b i ∈ insert p {y | y ∈ K ∧ l y = a} := by
    rw [hb]
    exact hS i.property
  have hex : ∃ i, b i = p := by
    by_contra! h
    have hcst : l.toLinearMap.toAffineMap = AffineMap.const ℝ (Ambient d) a := by
      refine AffineMap.ext_on b.tot ?_
      rintro _ ⟨i,rfl⟩
      exact ((mem_insert_iff.mp (hs i)).resolve_left (h i)).2
    exact ha.ne' (congrArg (fun u : Ambient d →ᵃ[ℝ] ℝ => u p) hcst)
  obtain ⟨i,hi⟩ := hex
  let : Fintype S := b.setFinite.fintype
  let e : S ≃ Option (Fin d) := Fintype.equivOfCardEq (by
    rw [b.card_eq_finrank_add_one,finrank_euclideanSpace_fin,Fintype.card_option,Fintype.card_fin])
  let e' := e.trans (Equiv.swap (e i) none)
  have he : e' i = none := Equiv.swap_apply_left _ _
  refine ⟨b.reindex e',by rw [b.reindex_apply,← he,e'.symm_apply_apply,hi],?_⟩
  intro j
  rw [b.reindex_apply]
  refine (mem_insert_iff.mp (hs _)).resolve_left ?_
  intro h
  have he' := b.ind.injective (h.trans hi.symm)
  exact Option.some_ne_none j ((e'.apply_symm_apply _).symm.trans ((congrArg e' he').trans he))

/-- The maximal determinant frame with bounded barycentric coordinates
on the entire section. -/
theorem exists_cap_frame (hK : IsCompact K) (hc : Convex ℝ K) (hp : p ∈ K)
    (ha : a < l p) (hsmall : volume.real {y | y ∈ K ∧ a ≤ l y} < volume.real K) :
    ∃ b : AffineBasis (Option (Fin d)) ℝ (Ambient d), b none = p ∧
      (∀ i, b (some i) ∈ K ∧ l (b (some i)) = a) ∧
      ∀ i z, z ∈ K → l z = a → |b.coord (some i) z| ≤ 1 := by
  obtain ⟨c,hc0,hc1⟩ := initial_cap_frame hK hc hp ha hsmall
  let D : Option (Fin d) → Set (Ambient d) :=
    fun j => j.elim {p} (fun _ => {y | y ∈ K ∧ l y = a})
  have hD (j) : IsCompact (D j) := by
    cases j with
    | none => exact isCompact_singleton
    | some i => exact hK.inter_right (isClosed_eq l.continuous continuous_const)
  have hmem : ∀ i, c i ∈ D i := by
    rintro (_|i)
    · exact hc0
    exact hc1 i
  have hcont : Continuous fun y : Option (Fin d) → Ambient d => c.toMatrix y := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_barycentric_coord c j).comp (continuous_apply i)
  obtain ⟨b,hb,hmax⟩ := (isCompact_pi_infinite hD).exists_isMaxOn ⟨c,hmem⟩
    hcont.matrix_det.abs.continuousOn
  have hdet : 0 < |(c.toMatrix b).det| := by
    refine lt_of_lt_of_le ?_ (hmax (show _ from hmem))
    simp
  have hu : IsUnit (c.toMatrix b) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hdet))
  obtain ⟨hi,ht⟩ := (c.isUnit_toMatrix_iff b).mp hu
  let b' : AffineBasis (Option (Fin d)) ℝ (Ambient d) := ⟨b,hi,ht⟩
  refine ⟨b',hb none,fun j => hb (some j),?_⟩
  intro i z hz he
  let y := Function.update b (some i) z
  have hy : ∀ j, y j ∈ D j := by
    intro j
    by_cases h : j = some i
    · subst j
      rw [show y (some i) = z by simp [y]]
      exact ⟨hz,he⟩
    rw [show y j = b j by simp [y,h]]
    exact hb j
  have hmat : (c.toMatrix b')ᵀ.updateCol (some i) (c.coords z) = (c.toMatrix y)ᵀ := by
    ext j k
    by_cases h : k = some i
    · subst k
      simp [y]
    simp [y,h,b']
    rfl
  have heq : (c.toMatrix b).det * b'.coord (some i) z = (c.toMatrix y).det := by
    have hj := congrFun (c.det_smul_coords_eq_cramer_coords b' z) (some i)
    rw [Matrix.cramer_apply,hmat,Matrix.det_transpose] at hj
    exact hj
  apply (mul_le_mul_iff_right₀ hdet).mp
  rw [mul_one,← abs_mul,heq]
  exact hmax hy

end KiwiLean.R191
