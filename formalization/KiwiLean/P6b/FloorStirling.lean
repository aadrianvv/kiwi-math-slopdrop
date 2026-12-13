import KiwiLean.P6b.FloorParts
import KiwiLean.P6b.StirlingProduct

/-! Apply the product Stirling estimate to the actual rounding witness. -/
namespace KiwiLean.P6b.FloorParts
open Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem big_tendsto {a : ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n ↦ big n (u n)) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have hd : 0 < a/2 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((M+1 : ℝ)/(a/2))
  filter_upwards [hu.eventually_const_lt (show a/2 < a by linarith),
    eventually_ge_atTop N] with n hu' hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hM := (div_lt_iff₀ hd).mp (hN.trans_le hn')
  have ha' : 0 ≤ u n := hd.le.trans hu'.le
  have hmul := mul_le_mul_of_nonneg_left hu'.le (Nat.cast_nonneg (α:=ℝ) n)
  have he := (error_bounds n ha').2
  unfold error at he
  exact_mod_cast (show (M : ℝ) ≤ big n (u n) by linarith only [hM,hmul,he])

theorem small_tendsto {b : ℝ} (t : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hv : Tendsto v atTop (𝓝 b)) (hb : 0 < b)
    (hm : ∀ᶠ n in atTop, (t:ℝ)*u n+v n = 1) :
    Tendsto (fun n ↦ small t n (u n)) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have hd : 0 < b/2 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((M : ℝ)/(b/2))
  filter_upwards [hu,hv.eventually_const_lt (show b/2 < b by linarith),
    hm,eventually_ge_atTop N] with n hu' hv' hm' hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hM := (div_lt_iff₀ hd).mp (hN.trans_le hn')
  have hmul := mul_le_mul_of_nonneg_left hv'.le (Nat.cast_nonneg (α:=ℝ) n)
  have he := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (error_bounds n hu').1
  have hs := small_eq n hu' (hd.le.trans hv'.le) hm'
  exact_mod_cast (show (M : ℝ) ≤ small t n (u n) by linarith only [hM,hmul,he,hs])

/-- The achieved counts use the same factorial product as the continuous
Stirling profile, with its discrete part sizes and no loss in the ratio. -/
theorem weight_relative {a b : ℝ} (t : ℕ) (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (ha : 0 < a) (hb : 0 < b) (hm : ∀ᶠ n in atTop, (t:ℝ)*u n+v n = 1) :
    Tendsto (fun n ↦ ((weight t n (u n) : ℝ) / n.factorial) /
      ((∏ i, stirlingModel (parts t n (u n) i)) / stirlingModel n)) atTop (𝓝 1) := by
  have hparts (i : Fin (t+1)) :
      Tendsto (fun n ↦ parts t n (u n) i) atTop atTop := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [parts,Fin.snoc_last] using
        small_tendsto t u v ((hu.eventually_const_lt ha).mono fun _ h ↦ h.le) hv hb hm
    · simpa only [parts,Fin.snoc_castSucc] using big_tendsto u hu ha
  have H := factorial_ratio_relative (fun n ↦ parts t n (u n)) id hparts tendsto_id
  convert H using 1
  ext n
  simp only [id_eq, ← Nat.cast_prod, parts_prod]

#print axioms weight_relative
end
end KiwiLean.P6b.FloorParts
