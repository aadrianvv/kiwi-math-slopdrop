import KiwiLean.R191.WetLower
import KiwiLean.R191.SymmetricCore

/-! # Wet-point gain from a cap and a translated patch

Given any wet point, enlarge its cap to exact volume t. Below the cap
of double height, put a half-scale copy of the original cap. If all old
points miss the enlarged cap, sending the part of the old hull inside
the copy towards the wet point at ratio 1/8 gives only newly gained
volume. Neither the shape of the body nor the direction of the cap is
restricted.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} {t : ℝ} {x : E}

theorem exact_cut_of_wet (hK : IsCompact K) (ht : t ∈ Ico 0 (μ.real K))
    (hx : x ∈ wetPart μ K t) :
    ∃ (l : E →L[ℝ] ℝ) (a : ℝ), l ≠ 0 ∧ a ≤ l x ∧ μ.real {z | z ∈ K ∧ a ≤ l z} = t := by
  obtain ⟨C,⟨hv,l,a,rfl⟩,hx⟩ := hx
  have hn : l ≠ 0 := by
    intro he
    have hsub : K ⊆ {z | z ∈ K ∧ a ≤ l z} := fun _ hz => ⟨hz,by simpa [he] using hx.2⟩
    exact ht.2.not_ge ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono hsub).trans hv)).trans_eq (ENNReal.toReal_ofReal ht.1))
  let C := {z | z ∈ K ∧ a ≤ l z}
  have hle : μ.real C ≤ t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal ht.1)
  rcases hle.eq_or_lt with he|hlt
  · exact ⟨l,a,hn,hx.2,he⟩
  obtain ⟨b,hb⟩ := exists_cut_volume μ hn hK (show t ∈ Icc 0 (μ.real K) from ⟨ht.1,ht.2.le⟩)
  have hba : b ≤ a := by
    by_contra! h
    apply hlt.not_ge
    rw [← hb]
    have hfin : μ C ≠ ⊤ := measure_ne_top_of_subset (fun _ hz => hz.1) hK.measure_ne_top
    exact measureReal_mono (fun _ hz => ⟨hz.1,h.le.trans hz.2⟩) hfin
  exact ⟨l,b,hn,hba.trans hx.2,hb⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cut_homothety (l : E →L[ℝ] ℝ) (x y : E) (r : ℝ) :
    l (AffineMap.homothety x r y) = (1-r) * l x + r * l y := by
  simp only [AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module,
    map_add,map_smul,smul_eq_mul]

/-- At sufficiently small cap volume the body must reach at least eight cap heights. -/
theorem exists_low_point (hK : IsCompact K) (hc : Convex ℝ K) (hvol : μ K = 1)
    {l : E →L[ℝ] ℝ} {w : E} (hw : w ∈ K) {a : ℝ} (ha : a ≤ l w)
    (ht : μ.real {z | z ∈ K ∧ a ≤ l z} < (1/8 : ℝ)^finrank ℝ E) :
    ∃ u ∈ K, l u = l w - 8*(l w - a) := by
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ K, l v < l w - 8*(l w - a) := by
    by_contra! h
    have hs : AffineMap.homothety w (1/8 : ℝ) '' K ⊆ {z | z ∈ K ∧ a ≤ l z} := by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨homothety_mem_convex hc hw hz (by constructor <;> norm_num),?_⟩
      rw [cut_homothety]
      linarith [h z hz]
    have hb := measureReal_mono (μ := μ) hs
      (measure_ne_top_of_subset (fun _ hz => hz.1) hK.measure_ne_top)
    rw [measureReal_homothety_image μ _ (by norm_num),show μ.real K = 1 by
      simp [Measure.real,hvol],mul_one] at hb
    exact ht.not_ge hb
  have hint : Set.OrdConnected (l '' K) := (hc.linear_image l.toLinearMap).ordConnected
  exact hint.out (mem_image_of_mem l hv) (mem_image_of_mem l hw) ⟨hv'.le,by linarith⟩

theorem measureReal_double_cap (hK : IsCompact K) (hc : Convex ℝ K)
    {l : E →L[ℝ] ℝ} {w : E} (hw : w ∈ K) (a : ℝ) :
    μ.real {z | z ∈ K ∧ l w - 2*(l w-a) ≤ l z} ≤
      (2 : ℝ)^finrank ℝ E * μ.real {z | z ∈ K ∧ a ≤ l z} := by
  let A := {z | z ∈ K ∧ l w - 2*(l w-a) ≤ l z}
  have hs : AffineMap.homothety w (1/2 : ℝ) '' A ⊆ {z | z ∈ K ∧ a ≤ l z} := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨homothety_mem_convex hc hw hz.1 (by constructor <;> norm_num),?_⟩
    rw [cut_homothety]
    linarith [hz.2]
  have hb := measureReal_mono (μ := μ) hs
    (measure_ne_top_of_subset (fun _ hz => hz.1) hK.measure_ne_top)
  rw [measureReal_homothety_image μ _ (by norm_num)] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^finrank ℝ E))
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num, one_pow,one_mul]

/-- Concrete forbidden and sampling patches for one wet point. -/
theorem wet_gain_patch (hK : IsCompact K) (hc : Convex ℝ K) (hvol : μ K = 1)
    (ht : 0 < t) (ht' : t < (1/8 : ℝ)^finrank ℝ E)
    (hx : x ∈ wetPart μ K t) :
    ∃ A D : Set E, A ⊆ K ∧ IsCompact A ∧ μ.real A ≤ (2:ℝ)^finrank ℝ E * t ∧
      D ⊆ K ∧ IsCompact D ∧ Convex ℝ D ∧ μ.real D = (1/2:ℝ)^finrank ℝ E * t ∧
      Disjoint D A ∧ ∀ S : Set E, S ⊆ K → Disjoint S A →
        (1/8:ℝ)^finrank ℝ E * μ.real (convexHull ℝ S ∩ D) ≤
          μ.real (convexHull ℝ (insert x S) \ convexHull ℝ S) := by
  have hxK := wetPart_subset μ K _ hx
  have htK : t < μ.real K := by
    rw [show μ.real K = 1 by simp [Measure.real,hvol]]
    exact ht'.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨l,a,hl,hax,he⟩ := exact_cut_of_wet μ hK ⟨ht.le,htK⟩ hx
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn ⟨x,hxK⟩ l.continuous.continuousOn
  have htop : ∀ z ∈ K, l z ≤ l w := fun _ hz => hmax hz
  have hwa : a < l w := by
    by_contra! h
    have hp : (l,a) ≠ (0 : CutParams E) := fun h => hl (congrArg Prod.fst h)
    have hzero : μ {z | z ∈ K ∧ a ≤ l z} = 0 :=
      measure_mono_null (fun z hz => le_antisymm hz.2 ((htop z hz.1).trans h))
        (measure_cut_boundary_zero μ hp)
    rw [Measure.real,hzero,ENNReal.toReal_zero] at he
    exact ht.ne he
  obtain ⟨u,hu,hu'⟩ := exists_low_point μ hK hc hvol hw hwa.le (he.trans_lt ht')
  let C := {z | z ∈ K ∧ a ≤ l z}
  let A := {z | z ∈ K ∧ l w - 2*(l w-a) ≤ l z}
  let D := AffineMap.homothety u (1/2 : ℝ) '' C
  have hC : IsCompact C := hK.inter_right (isClosed_le continuous_const l.continuous)
  have hCc : Convex ℝ C := hc.inter (convex_halfSpace_ge l.toLinearMap.isLinear a)
  have hD : D ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    exact homothety_mem_convex hc hu hz.1 (by constructor <;> norm_num)
  refine ⟨A,D,fun _ hz => hz.1,hK.inter_right (isClosed_le continuous_const l.continuous),
    (measureReal_double_cap μ hK hc hw a).trans_eq (by rw [he]),hD,
    hC.image (AffineMap.continuous_of_finiteDimensional _),hCc.affine_image _,
    (measureReal_homothety_image μ u (by norm_num : (0:ℝ) ≤ 1/2) C).trans
      (congrArg (fun z => (1/2:ℝ)^finrank ℝ E * z) he),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hv
    have hb := hv.2
    rw [cut_homothety] at hb
    linarith [htop z hz.1]
  · intro S hS hSA
    have hle : convexHull ℝ S ⊆ {z | l z < l w - 2*(l w-a)} :=
      convexHull_min (fun z hz => lt_of_not_ge (fun h =>
        Set.disjoint_left.mp hSA hz ⟨hS hz,h⟩)) (convex_halfSpace_lt l.toLinearMap.isLinear _)
    have hs : AffineMap.homothety x (1/8 : ℝ) '' (convexHull ℝ S ∩ D) ⊆
        convexHull ℝ (insert x S) \ convexHull ℝ S := by
      rintro _ ⟨_,⟨hv,z,hz,rfl⟩,rfl⟩
      refine ⟨homothety_mem_convex (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (mem_insert _ _)) (convexHull_mono (subset_insert _ _) hv)
        (by constructor <;> norm_num),?_⟩
      intro hh
      have hb := hle hh
      change l _ < _ at hb
      rw [cut_homothety,cut_homothety] at hb
      linarith [hz.2]
    rw [← measureReal_homothety_image μ x (by norm_num : (0:ℝ) ≤ 1/8)]
    exact measureReal_mono hs (measure_ne_top_of_subset
      (sdiff_subset.trans (convexHull_min (insert_subset hxK hS) hc)) hK.measure_ne_top)

end KiwiLean.R191
end

