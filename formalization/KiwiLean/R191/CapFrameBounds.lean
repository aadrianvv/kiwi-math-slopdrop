import KiwiLean.R191.CapFrame

/-!
# R191 lower bounds: dimension-free coordinate bounds

The maximal section frame controls points below the cut by projecting
from the apex. A cap of volume less than half to the d admits a point
at least one cap height below its section. Projecting towards that point
controls all the cap coordinates as well.
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Set
open scoped ENNReal

namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)} {l : Ambient d →L[ℝ] ℝ} {a : ℝ}

/-- The two coordinate estimates needed for uniformly large local gates. -/
structure CapFrameBounds (K C : Set (Ambient d)) (b : AffineBasis (Option (Fin d)) ℝ (Ambient d)) :
    Prop where
  mem : ∀ i, b i ∈ C
  height : ∀ z ∈ C, b.coord none z ∈ Icc (0:ℝ) 1
  bounded : ∀ z ∈ C, ∀ i, |b.coord (some i) z| ≤ 4
  outside : ∀ z ∈ K, z ∉ C → b.coord none z < 0 ∧
    ∀ i, |b.coord (some i) z| ≤ 1 - b.coord none z

theorem affine_eval_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    u (lineMap x y t) = (1-t) * u x + t * u y := by
  rw [lineMap_apply_module]
  exact Convex.combo_affine_apply (sub_add_cancel _ _)

theorem volumeReal_homothety (x : Ambient d) (r : ℝ) (hr : 0 ≤ r) (S : Set (Ambient d)) :
    volume.real (homothety x r '' S) = r^d * volume.real S := by
  rw [Measure.real_def,Measure.real_def,Measure.addHaar_image_homothety,
    finrank_euclideanSpace_fin,abs_of_nonneg (pow_nonneg hr _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

private theorem max_above_cut (hK : IsCompact K) (hvol : volume K = 1)
    (hpos : 0 < volume.real {y | y ∈ K ∧ a ≤ l y})
    (hsmall : volume.real {y | y ∈ K ∧ a ≤ l y} < 1) :
    ∃ p ∈ K, a < l p ∧ ∀ z ∈ K, l z ≤ l p := by
  have hn : K.Nonempty := nonempty_of_measure_ne_zero (by rw [hvol]; exact one_ne_zero)
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hn l.continuous.continuousOn
  refine ⟨p,hp,?_,fun _ hz => hmax hz⟩
  have hla : (l,a) ≠ (0 : CutParams (Ambient d)) := by
    intro he
    have hl := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    change l = 0 at hl
    change a = 0 at ha
    simp [hl,ha,Measure.real_def,hvol] at hsmall
  by_contra! h
  have hs : {y | y ∈ K ∧ a ≤ l y} ⊆ {y | a = l y} :=
    fun z hz => hz.2.antisymm ((hmax hz.1).trans h)
  have hz := measure_mono_null hs (measure_cut_boundary_zero volume hla)
  simp [Measure.real_def,hz] at hpos

private theorem abs_coord_in_cap {b : AffineBasis (Option (Fin d)) ℝ (Ambient d)}
    (hc : Convex ℝ K) (hsec : ∀ i z, z ∈ K → b.coord none z = 0 → |b.coord (some i) z| ≤ 1)
    {w : Ambient d} (hw : w ∈ K) (hw' : b.coord none w < -1)
    (hw'' : ∀ i, |b.coord (some i) w| ≤ 1 - b.coord none w)
    {z : Ambient d} (hz : z ∈ K) (hz' : b.coord none z ∈ Icc (0:ℝ) 1) (i : Fin d) :
    |b.coord (some i) z| ≤ 4 := by
  let r := b.coord none z / (b.coord none z - b.coord none w)
  have ht : 0 < b.coord none z - b.coord none w := by linarith [hz'.1]
  have hr : 0 ≤ r := div_nonneg hz'.1 ht.le
  have hr' : r ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith [hz'.2])
  have he : r * (b.coord none z - b.coord none w) = b.coord none z :=
    div_mul_cancel₀ _ ht.ne'
  have hy : lineMap z w r ∈ K := hc.lineMap_mem hz hw ⟨hr,by linarith⟩
  have he' : b.coord none (lineMap z w r) = 0 := by
    rw [affine_eval_line]
    linarith
  have ha := abs_le.mp (hsec i _ hy he')
  simp only [affine_eval_line] at ha
  have hh : r * (1 - b.coord none w) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hz'.2 (show 0 ≤ 1-r by linarith)]
  have hs : |r * b.coord (some i) w| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hw'' i) hr).trans hh
  have hb : |(1-r) * b.coord (some i) z| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-r by linarith)] at hb
  nlinarith [abs_nonneg (b.coord (some i) z)]

/-- Normalize any sufficiently small positive-volume cap, uniformly
in its orientation, shape, and the shape of the container. -/
theorem exists_cap_frame_bounds (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) {t : ℝ≥0∞} (hC : C ∈ smallCaps volume K t)
    (hpos : 0 < volume.real C) (hsmall : volume.real C < (1/2:ℝ)^d) :
    ∃ b : AffineBasis (Option (Fin d)) ℝ (Ambient d), CapFrameBounds K C b := by
  have hr : volume.real K = 1 := by simp [Measure.real_def,hvol]
  have hlt : volume.real C < 1 :=
    hsmall.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨_,l,a,e⟩ := hC
  obtain ⟨p,hp,ha,hmax⟩ := max_above_cut hK hvol (e ▸ hpos) (e ▸ hlt)
    (l := l) (a := a)
  obtain ⟨b,hb,hb',hsec⟩ := exists_cap_frame hK hc hp ha
    (by rw [← e,hr]; exact hlt)
  have he (z : Ambient d) : l z = (l p - a) * b.coord none z + a := by
    have hh : l.toLinearMap.toAffineMap = (l p - a) • b.coord none +
        AffineMap.const ℝ (Ambient d) a := by
      apply AffineMap.ext_on b.tot
      rintro _ ⟨i,rfl⟩
      change l (b i) = (l p - a) * b.coord none (b i) + a
      cases i with
      | none => rw [b.coord_apply_eq,hb]; ring
      | some i => rw [(hb' i).2,b.coord_apply_ne (by simp)]; ring
    exact congrArg (fun u : Ambient d →ᵃ[ℝ] ℝ => u z) hh
  have hsec' (i : Fin d) (z : Ambient d) (hz : z ∈ K) (hz' : b.coord none z = 0) :
      |b.coord (some i) z| ≤ 1 := hsec i z hz (by rw [he,hz',mul_zero,zero_add])
  have hsign (z : Ambient d) (hz : z ∈ K) : z ∈ C ↔ 0 ≤ b.coord none z := by
    rw [e,mem_ofPred, and_iff_right hz,he,le_add_iff_nonneg_left]
    exact mul_nonneg_iff_of_pos_left (sub_pos.mpr ha)
  have hheight (z : Ambient d) (hz : z ∈ C) : b.coord none z ∈ Icc (0:ℝ) 1 := by
    have hzK := (show z ∈ {y | y ∈ K ∧ a ≤ l y} from e ▸ hz).1
    refine ⟨(hsign z hzK).mp hz, (mul_le_mul_iff_right₀ (sub_pos.mpr ha)).mp ?_⟩
    linarith [he z,hmax z hzK]
  have hbelow (z : Ambient d) (hz : z ∈ K) (hz' : b.coord none z < 0) (i : Fin d) :
      |b.coord (some i) z| ≤ 1 - b.coord none z := by
    let r := 1 - b.coord none z
    have hr : 1 < r := by unfold r; linarith
    have hr' := zero_lt_one.trans hr
    have hy := hc.lineMap_mem (show b none ∈ K by rwa [hb]) hz
      (show r⁻¹ ∈ Icc (0:ℝ) 1 from ⟨(inv_pos.mpr hr').le,inv_le_one_of_one_le₀ hr.le⟩)
    have hzero : b.coord none (lineMap (b none) z r⁻¹) = 0 := by
      rw [affine_eval_line,b.coord_apply_eq]
      have h := inv_mul_cancel₀ hr'.ne'
      change r⁻¹ * (1 - b.coord none z) = 1 at h
      linarith
    have h := hsec' i _ hy hzero
    rw [affine_eval_line,b.coord_apply_ne (by simp),mul_zero,zero_add,abs_mul,
      abs_of_pos (inv_pos.mpr hr')] at h
    exact (inv_mul_le_iff₀ hr').mp h |>.trans_eq (mul_one _)
  have hex : ∃ w ∈ K, b.coord none w < -1 := by
    by_contra! h
    have hs : homothety p (1/2:ℝ) '' K ⊆ C := by
      rintro _ ⟨w, hw, rfl⟩
      rw [homothety_eq_lineMap]
      apply (hsign _ (hc.lineMap_mem hp hw (by constructor <;> norm_num))).mpr
      rw [affine_eval_line,← hb,b.coord_apply_eq]
      linarith [h w hw]
    apply hsmall.not_ge
    have hm := measureReal_mono (μ := volume) hs
      (measure_ne_top_of_subset (show C ⊆ K by rw [e]; exact fun _ h => h.1) hK.measure_ne_top)
    rwa [volumeReal_homothety _ _ (by norm_num),hr,mul_one] at hm
  obtain ⟨w,hw,hw'⟩ := hex
  refine ⟨b,⟨?_,hheight,?_,?_⟩⟩
  · rw [e]
    rintro (_|i)
    · rw [hb]
      exact ⟨hp,ha.le⟩
    · exact ⟨(hb' i).1,(hb' i).2.ge⟩
  · intro z hz i
    exact abs_coord_in_cap hc hsec' hw hw' (hbelow w hw (by linarith))
      (show z ∈ {y | y ∈ K ∧ a ≤ l y} from e ▸ hz).1 (hheight z hz) i
  · intro z hz hz'
    have hneg : b.coord none z < 0 := not_le.mp (fun h => hz' ((hsign z hz).mpr h))
    exact ⟨hneg,hbelow z hz hneg⟩

end KiwiLean.R191
