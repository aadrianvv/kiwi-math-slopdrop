import KiwiLean.R191.CapFrameBounds

/-!
# R191 lower bounds: placing the gate centers

In the normalized cap simplex, use as old points the section barycenter
and the d edge midpoints joining its vertices to the apex. The two tip
centers lie just above and just below the midpoint plane. Affine forms
q describe this new chart; no Euclidean aspect-ratio bound is needed.
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Set
open scoped ENNReal

namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)}

noncomputable def gateGap (d : ℕ) : ℝ := 1 / (128 * ((d:ℝ)+1))

theorem gateGap_pos (d : ℕ) : 0 < gateGap d := by unfold gateGap; positivity

theorem gateGap_small (d : ℕ) : gateGap d ≤ 1 / 128 := by
  unfold gateGap
  gcongr
  linarith [(Nat.cast_nonneg (α := ℝ) d)]

/-- A chart with a rear coordinate (none) and d side coordinates. -/
structure GateChart (K C : Set (Ambient d)) where
  q : Option (Fin d) → Ambient d →ᵃ[ℝ] ℝ
  p : Option (Fin d) → Ambient d
  x : Ambient d
  y : Ambient d
  p_mem : ∀ i, p i ∈ C
  x_mem : x ∈ C
  y_mem : y ∈ C
  values : ∀ i j, q i (p j) = if i = j then 1 else 0
  above : q none x = -gateGap d
  below : q none y = gateGap d
  sides_x : ∀ i, 32 * gateGap d ≤ q (some i) x
  sides_y : ∀ i, 32 * gateGap d ≤ q (some i) y
  bounded : ∀ z ∈ C, ∀ i, |q i z| ≤ 10
  outside : ∀ z ∈ K, z ∉ C → 1 ≤ q none z ∧ ∀ i, |q i z| ≤ 4 * q none z

private theorem gate_rear {b : AffineBasis (Option (Fin d)) ℝ (Ambient d)}
    (hd : 0 < d) (hc : Convex ℝ C) (hb : CapFrameBounds K C b) :
    ∃ r ∈ C, b.coord none r = 0 ∧ ∀ i, b.coord (some i) r = (d:ℝ)⁻¹ := by
  let T := (Finset.univ : Finset (Option (Fin d))).erase none
  have ht : T.card = d := by simp [T]
  have hn := Finset.card_pos.mp (ht.symm ▸ hd)
  let r := T.centroid ℝ b
  have h0 : b.coord none r = 0 :=
    b.coord_apply_combination_of_notMem (by simp [T])
      (T.sum_centroidWeights_eq_one_of_nonempty ℝ hn)
  have he (i : Fin d) : b.coord (some i) r = (d:ℝ)⁻¹ := by
    rw [show r = T.centroid ℝ b by rfl,b.coord_apply_centroid (by simp [T]),ht]
  refine ⟨r,?_,h0,he⟩
  have hsub : range b ⊆ C := range_subset_iff.mpr hb.mem
  apply convexHull_min hsub hc
  rw [b.convexHull_eq_nonneg_coord]
  rintro (_|i)
  · exact h0.ge
  · rw [he]; positivity

theorem exists_gate_chart (hd : 0 < d) (hc : Convex ℝ C)
    {b : AffineBasis (Option (Fin d)) ℝ (Ambient d)} (hb : CapFrameBounds K C b) :
    Nonempty (GateChart K C) := by
  obtain ⟨r,hr,hr0,hr1⟩ := gate_rear hd hc hb
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdinv : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hpos := gateGap_pos d
  have hsm := gateGap_small d
  let h : Ambient d →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - (2:ℝ) • b.coord none
  let v (i : Fin d) : Ambient d →ᵃ[ℝ] ℝ := (2:ℝ) • b.coord (some i) - (2 * (d:ℝ)⁻¹) • h
  let q (j : Option (Fin d)) := j.elim h v
  let p (j : Option (Fin d)) := j.elim r (fun i => lineMap (b (some i)) (b none) (1/2:ℝ))
  let tip (s : ℝ) := lineMap r (b none) ((1-s)/2)
  have hh (z) : q none z = 1 - 2 * b.coord none z := rfl
  have hv (i z) : q (some i) z = 2 * b.coord (some i) z - 2 * (d:ℝ)⁻¹ * q none z := rfl
  have ht (s) : q none (tip s) = s := by
    rw [hh]
    unfold tip
    rw [affine_eval_line,hr0,b.coord_apply_eq]
    ring
  have htip (s) (hs : s ∈ Icc (-gateGap d) (gateGap d)) (i : Fin d) :
      32 * gateGap d ≤ q (some i) (tip s) := by
    have hc' : 32 * gateGap d * (d:ℝ) ≤ 1/2 := by
      unfold gateGap
      field_simp
      linarith
    rw [hv,ht]
    unfold tip
    rw [affine_eval_line,hr1,b.coord_apply_ne (by simp)]
    field_simp
    linarith [hs.2]
  have hmem (s) (hs : s ∈ Icc (-gateGap d) (gateGap d)) : tip s ∈ C :=
    hc.lineMap_mem hr (hb.mem none) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hmin : -gateGap d ≤ gateGap d := by linarith
  refine ⟨⟨q,p,tip (-gateGap d),tip (gateGap d),?_,hmem _ ⟨le_rfl,hmin⟩,
    hmem _ ⟨hmin,le_rfl⟩,?_,ht _,ht _,htip _ ⟨le_rfl,hmin⟩,htip _ ⟨hmin,le_rfl⟩,?_,?_⟩⟩
  · rintro (_|i)
    · exact hr
    · exact hc.lineMap_mem (hb.mem _) (hb.mem _) (by constructor <;> norm_num)
  · have hn : q none (p none) = 1 := by
      rw [hh,show p none = r by rfl,hr0]
      ring
    have hz (j : Fin d) : q none (p (some j)) = 0 := by
      rw [hh,show p (some j) = lineMap (b (some j)) (b none) (1/2:ℝ) by rfl,
        affine_eval_line,b.coord_apply_ne (by simp),b.coord_apply_eq]
      ring
    rintro (_|i) (_|j)
    · simpa only [ite_true] using hn
    · simp [hz]
    · rw [hv,hn,show p none = r by rfl,hr1]
      simp only [Option.some_ne_none,ite_false]
      ring
    · rw [hv,hz,show p (some j) = lineMap (b (some j)) (b none) (1/2:ℝ) by rfl,
        affine_eval_line,b.coord_apply,b.coord_apply_ne (by simp)]
      by_cases h : i = j <;> simp [h]
      ring
  · intro z hz i
    have hb0 := hb.height z hz
    have hh0 : |q none z| ≤ 1 := by
      rw [hh,abs_le]
      constructor <;> linarith [hb0.1,hb0.2]
    cases i with
    | none => exact hh0.trans (by norm_num)
    | some i =>
      have hi := abs_le.mp (hb.bounded z hz i)
      have hd0 : |(d:ℝ)⁻¹ * q none z| ≤ 1 := by
        rw [abs_mul,abs_of_pos (inv_pos.mpr hd')]
        exact (mul_le_mul_of_nonneg_right hdinv (abs_nonneg _)).trans (by simpa using hh0)
      rw [hv,mul_assoc (2:ℝ) (d:ℝ)⁻¹,abs_le]
      constructor <;> linarith [(abs_le.mp hd0).1,(abs_le.mp hd0).2]
  · intro z hz hz'
    obtain ⟨h0,h1⟩ := hb.outside z hz hz'
    have hq : 1 ≤ q none z := by rw [hh]; linarith
    refine ⟨hq,?_⟩
    rintro (_|i)
    · rw [abs_of_pos (zero_lt_one.trans_le hq)]
      linarith
    · have hmul := mul_le_mul_of_nonneg_right hdinv (zero_le_one.trans hq)
      have hnon := mul_nonneg (inv_pos.mpr hd').le (zero_le_one.trans hq)
      rw [hv,mul_assoc (2:ℝ) (d:ℝ)⁻¹,abs_le]
      constructor <;> linarith [hh z,(abs_le.mp (h1 i)).1,(abs_le.mp (h1 i)).2]

noncomputable def gateRadius (d : ℕ) := gateGap d / (100 * ((d:ℝ)+1))

theorem gateRadius_pos (d : ℕ) : 0 < gateRadius d := by
  unfold gateRadius
  have := gateGap_pos d
  positivity

theorem gateRadius_le (d : ℕ) : gateRadius d ≤ gateGap d / 100 := by
  unfold gateRadius
  exact div_le_div_of_nonneg_left (gateGap_pos d).le (by norm_num)
    (by linarith [(Nat.cast_nonneg (α := ℝ) d)])

end KiwiLean.R191
