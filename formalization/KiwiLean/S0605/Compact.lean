module

public import KiwiLean.S0605.Periodic

@[expose] public section

namespace KiwiLean.S0605

noncomputable section

def CompactCandidate (p : Point) : Prop := (Lat 12 p ∨ Lat 15 p) ∧ ¬Lat 10 p

def CompactRed : Set Point := {p | Lat 10 p}

def CompactBlue : Set Point := {p | CompactCandidate p}

abbrev CompactResidue := Fin 60 × Fin 60

def compactResiduePoint (r : CompactResidue) : Point := ((r.1.val : ℤ), (r.2.val : ℤ))

instance (p : Point) : Decidable (CompactCandidate p) := by
  unfold CompactCandidate
  infer_instance

def compactRedResidues : Finset CompactResidue :=
  Finset.univ.filter fun r => Lat 10 (compactResiduePoint r)

def compactBlueResidues : Finset CompactResidue :=
  Finset.univ.filter fun r => CompactCandidate (compactResiduePoint r)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem card_compactRedResidues : compactRedResidues.card = 36 := by
  decide +kernel

theorem card_compactBlueResidues : compactBlueResidues.card = 36 := by
  decide +kernel

theorem exists_screen_of_lat_general {a k : ℤ} (ha : 0 < a) (hak : a < k) {r b : Point}
    (hr : Lat a r) (hd : Lat k (b - r)) (hne : b - r ≠ 0) :
    ∃ q : Point, Lat a q ∧ q ≠ r ∧ q ≠ b ∧
      toReal q ∈ openSegment ℝ (toReal r) (toReal b) := by
  have hkpos : 0 < k := ha.trans hak
  have hk0 : k ≠ 0 := ne_of_gt hkpos
  let u : Point := ((b - r).1 / k, (b - r).2 / k)
  have hu : k • u = b - r := by
    apply Prod.ext
    · change k * ((b - r).1 / k) = (b - r).1
      rw [mul_comm]
      exact Int.ediv_mul_cancel hd.1
    · change k * ((b - r).2 / k) = (b - r).2
      rw [mul_comm]
      exact Int.ediv_mul_cancel hd.2
  have hu0 : u ≠ 0 := by
    intro hu0
    apply hne
    rw [← hu, hu0, smul_zero]
  let q : Point := r + a • u
  have hqred : Lat a q := Lat.add hr (Lat.self_smul a u)
  have hqr : q ≠ r := by
    intro hqr
    have hau : a • u = 0 := by
      apply add_left_cancel (a := r)
      simpa [q] using hqr
    rcases smul_eq_zero.mp hau with h | h
    · exact ha.ne' h
    · exact hu0 h
  have hb_eq : b = r + k • u := by
    rw [hu]
    abel
  have hqb : q ≠ b := by
    intro hqb
    have hku : a • u = k • u := by
      apply add_left_cancel (a := r)
      simpa [q, hb_eq] using hqb
    have hsub : (a - k) • u = 0 := by
      rw [sub_smul, hku, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · omega
    · exact hu0 h
  have haRpos : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hkRpos : (0 : ℝ) < k := Int.cast_pos.mpr hkpos
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkRpos
  have ht0 : 0 < (a : ℝ) / k := div_pos haRpos hkRpos
  have ht1 : (a : ℝ) / k < 1 := by
    rw [div_lt_one hkRpos]
    exact_mod_cast hak
  have hEq : toReal q = AffineMap.lineMap (toReal r) (toReal b) ((a : ℝ) / k) := by
    rw [AffineMap.lineMap_apply_module', hb_eq]
    simp only [q, toReal_add, toReal_smul]
    rw [add_sub_cancel_left, smul_smul]
    have htk : (a : ℝ) / k * (k : ℝ) = a := by field_simp
    rw [htk]
    abel
  refine ⟨q, hqred, hqr, hqb, ?_⟩
  rw [hEq]
  exact lineMap_mem_openSegment ℝ (toReal r) (toReal b) ⟨ht0, ht1⟩

theorem exists_compact_screen {b : Point} (hb : CompactCandidate b) :
    ∃ q : Point, Lat 10 q ∧ q ≠ 0 ∧ q ≠ b ∧
      toReal q ∈ openSegment ℝ (toReal 0) (toReal b) := by
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    exact hb.2 (by simp [Lat])
  have hd : Lat 12 (b - 0) ∨ Lat 15 (b - 0) := by
    simpa using hb.1
  rcases hd with h12 | h15
  · exact exists_screen_of_lat_general (by norm_num) (by norm_num)
      (by simp [Lat]) h12 (by simpa using hb0)
  · exact exists_screen_of_lat_general (by norm_num) (by norm_num)
      (by simp [Lat]) h15 (by simpa using hb0)

theorem not_planarRedMatching_of_zero_screens {R B : Set Point} (z : RealPoint)
    (hR0 : (0 : Point) ∈ R)
    (hscreen : ∀ b ∈ B, ∃ q ∈ R, q ≠ 0 ∧ q ≠ b ∧
      toReal q ∈ openSegment ℝ (toReal 0) (toReal b))
    (m : RealPoint → RealPoint)
    (h : PlanarRedMatching (translatedPoint z '' R) (translatedPoint z '' B) m) : False := by
  classical
  rcases h with ⟨hmRed, hdisj⟩
  have hex : ∀ r : Point, r ∈ R →
      ∃ b : Point, b ∈ B ∧ m (z + toReal r) = z + toReal b := by
    intro r hr
    have hmem : m (z + toReal r) ∈ translatedPoint z '' B :=
      hmRed _ ⟨r, hr, rfl⟩
    obtain ⟨b, hb, heq⟩ := hmem
    exact ⟨b, hb, heq.symm⟩
  let mInt : Point → Point := fun r =>
    if hr : r ∈ R then (hex r hr).choose else 0
  have hmIntB : ∀ r, r ∈ R → mInt r ∈ B := by
    intro r hr
    simp only [mInt, dite_eq_left hr]
    exact (hex r hr).choose_spec.1
  have hmIntEq : ∀ r, r ∈ R → m (z + toReal r) = z + toReal (mInt r) := by
    intro r hr
    simp only [mInt, dite_eq_left hr]
    exact (hex r hr).choose_spec.2
  obtain ⟨q, hqR, hq0, hqb, hqopen⟩ := hscreen (mInt 0) (hmIntB 0 hR0)
  have hne : z + toReal (0 : Point) ≠ z + toReal q := by
    intro heq
    apply hq0
    apply toReal_injective
    exact (add_left_cancel heq).symm
  have hd := hdisj _ ⟨0, hR0, rfl⟩ _ ⟨q, hqR, rfl⟩ hne
  simp only [translatedPoint] at hd
  rw [hmIntEq 0 hR0, hmIntEq q hqR] at hd
  have hnot : z + toReal q ∉ segment ℝ (z + toReal q) (z + toReal (mInt q)) :=
    Set.disjoint_left.mp hd ((mem_segment_translate ℝ z).mpr
      (openSegment_subset_segment ℝ (toReal 0) (toReal (mInt 0)) hqopen))
  exact hnot (left_mem_segment ℝ (z + toReal q) (z + toReal (mInt q)))

def CompactTranslatedRed (z : RealPoint) : Set RealPoint := translatedPoint z '' CompactRed

def CompactTranslatedBlue (z : RealPoint) : Set RealPoint := translatedPoint z '' CompactBlue

theorem not_planarRedMatching_compactTranslated (z : RealPoint) (m : RealPoint → RealPoint) :
    PlanarRedMatching (CompactTranslatedRed z) (CompactTranslatedBlue z) m → False := by
  intro h
  apply not_planarRedMatching_of_zero_screens (R := CompactRed) (B := CompactBlue)
    z (by simp [CompactRed, Lat]) ?_ m h
  intro b hb
  obtain ⟨q, hq, hq0, hqb, hqopen⟩ := exists_compact_screen hb
  exact ⟨q, hq, hq0, hqb, hqopen⟩

end

end KiwiLean.S0605
