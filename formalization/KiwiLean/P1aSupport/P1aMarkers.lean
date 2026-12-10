module

public import KiwiLean.P1aSupport.P1aThresholds

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

noncomputable def cappedMass {ι : Type*} [Fintype ι] (mass : ι → ℝ) : ℝ :=
  ∑ i, min (mass i) 1

noncomputable def threshold (stock cuts : ℕ) : ℝ := (stock:ℝ)/(cuts:ℝ)

theorem threshold_ge_one {c x : ℕ} (hx : 0 < x) (h : x ≤ c) :
    1 ≤ threshold c x := by
  have H := excess_nonneg hx h
  unfold excess at H
  unfold threshold
  linarith

theorem over_one_count_le_capped {ι : Type*} [Fintype ι] (mass : ι → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (I : Finset ι) (hI : ∀ i ∈ I, 1 < mass i) :
    (I.card:ℝ) ≤ cappedMass mass := by
  unfold cappedMass
  calc
    _ = ∑ _ ∈ I, (1:ℝ) := by simp
    _ = ∑ i ∈ I, min (mass i) 1 := by
      exact Finset.sum_congr rfl (fun i hi => (min_eq_right (hI i hi).le).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => le_min (hm i) zero_le_one)

noncomputable def marker {ι : Type*} [Fintype ι] (stock cuts : ι → ℕ)
    (mass : ι → ℝ) (r : ℕ) (i : ι) : ℝ :=
  max (mass i-threshold (stock i) (cuts i)) 0 * max ((r:ℝ)-cappedMass mass) 0

theorem marker_pos_iff {ι : Type*} [Fintype ι] (stock cuts : ι → ℕ)
    (mass : ι → ℝ) (r : ℕ) (i : ι) :
    0 < marker stock cuts mass r i ↔ threshold (stock i) (cuts i) < mass i ∧
        cappedMass mass < r := by
  have Ha : 0 ≤ max (mass i-threshold (stock i) (cuts i)) 0 := le_max_right _ _
  have Hb : 0 ≤ max ((r:ℝ)-cappedMass mass) 0 := le_max_right _ _
  unfold marker
  rw [mul_pos_iff]
  simp only [not_lt.mpr Ha,not_lt.mpr Hb,false_and,or_false]
  simp only [lt_max_iff,lt_irrefl,or_false,sub_pos]

theorem marker_row_cap {ι : Type*} [Fintype ι] (stock cuts : ι → ℕ)
    (mass : ι → ℝ) (r : ℕ) (hr : 0 < r)
    (hm : ∀ i, 0 ≤ mass i) (hx : ∀ i, 0 < cuts i ∧ cuts i ≤ stock i)
    (I : Finset ι) (hI : ∀ i ∈ I, 0 < marker stock cuts mass r i) : I.card < r := by
  by_cases h : I.Nonempty
  · obtain ⟨j,hj⟩ := h
    have H := over_one_count_le_capped mass hm I (fun i hi =>
      (threshold_ge_one (hx i).1 (hx i).2).trans_lt ((marker_pos_iff _ _ _ _ _).mp (hI i hi)).1)
    have H' := ((marker_pos_iff _ _ _ _ _).mp (hI j hj)).2
    exact_mod_cast H.trans_lt H'
  · have H : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [H] using hr

theorem marker_column_cap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (stock cuts : ι → ℕ) (mass : κ → ι → ℝ) (r : ℕ) (i : ι)
    (hx : 0 < cuts i ∧ cuts i ≤ stock i)
    (hm : ∀ a, 0 ≤ mass a i) (hTotal : ∑ a, mass a i = stock i)
    (J : Finset κ) (hJ : ∀ a ∈ J, 0 < marker stock cuts (mass a) r i) :
    J.card < cuts i := by
  by_cases hN : J.Nonempty
  · obtain ⟨a,ha⟩ := hN
    have hEach : ∀ a ∈ J, threshold (stock i) (cuts i) < mass a i := fun a ha =>
      ((marker_pos_iff _ _ _ _ _).mp (hJ a ha)).1
    have HH : (∑ _ ∈ J, threshold (stock i) (cuts i)) < ∑ a ∈ J, mass a i :=
      Finset.sum_lt_sum (fun a ha => (hEach a ha).le) ⟨a,ha,hEach a ha⟩
    simp only [Finset.sum_const,nsmul_eq_mul] at HH
    have Hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun a _ _ => hm a)
    rw [hTotal] at Hsum
    have hCut := HH.trans_le Hsum
    have hTh : 0 < threshold (stock i) (cuts i) :=
      zero_lt_one.trans_le (threshold_ge_one hx.1 hx.2)
    have hID : (cuts i:ℝ)*threshold (stock i) (cuts i) = (stock i:ℝ) := by
      unfold threshold
      field_simp [show (cuts i:ℝ) ≠ 0 by exact_mod_cast hx.1.ne']
    rw [← hID] at hCut
    exact_mod_cast (lt_of_mul_lt_mul_right hCut hTh.le)
  · have H : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    simpa [H] using hx.1

theorem zero_markers_supply_witnesses {ι : Type*} [Fintype ι] (p r : ℕ) (hp : 0 < p)
    (stock cuts : ι → ℕ) (mass : ι → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (hTotal : (p:ℝ)*(∑ i, mass i) = ∑ i, (stock i:ℝ))
    (hSlack : ∀ I : Finset ι, I.card < r →
      (p:ℝ)*(∑ i ∈ I, excess (stock i) (cuts i)) ≤
        (∑ i, (stock i:ℝ)) - (p:ℝ)*(r:ℝ))
    (hZero : ∀ i, marker stock cuts mass r i = 0) : (r:ℝ) ≤ cappedMass mass := by
  classical
  by_contra ht
  have hShort : cappedMass mass < r := lt_of_not_ge ht
  let I := Finset.univ.filter (fun i => 1 < mass i)
  have HI : I.card < r := by
    have H := over_one_count_le_capped mass hm I (fun i hi => (Finset.mem_filter.mp hi).2)
    exact_mod_cast H.trans_lt hShort
  have HK (i : ι) : mass i ≤ threshold (stock i) (cuts i) := by
    by_contra h
    have H := (marker_pos_iff _ _ _ _ _).mpr ⟨lt_of_not_ge h,hShort⟩
    simp only [hZero i,lt_irrefl] at H
  have HE : (∑ i, mass i)-cappedMass mass = ∑ i ∈ I, (mass i-1) := by
    unfold cappedMass
    rw [← Finset.sum_sub_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 1 < mass i
    · simp [h,min_eq_right h.le]
    · simp [h,min_eq_left (le_of_not_gt h)]
  have HB : (∑ i ∈ I, (mass i-1)) ≤ ∑ i ∈ I, excess (stock i) (cuts i) :=
    Finset.sum_le_sum (fun i _ => sub_le_sub_right (HK i) _)
  have HP : (0:ℝ)<p := by exact_mod_cast hp
  have H := (mul_le_mul_of_nonneg_left HB HP.le).trans (hSlack I HI)
  rw [← HE,mul_sub,hTotal] at H
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hShort HP)) (by linarith)

#print axioms marker_row_cap
#print axioms marker_column_cap
#print axioms zero_markers_supply_witnesses
end KiwiLean.P1a
