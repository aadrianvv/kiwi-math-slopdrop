module

public import Mathlib.Data.Int.GCD
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

@[expose] public section

namespace KiwiLean.S0605

abbrev Point := ℤ × ℤ

def Lat (k : ℤ) (p : Point) : Prop := k ∣ p.1 ∧ k ∣ p.2

def Candidate (p : Point) : Prop := (Lat 6 p ∨ Lat 7 p) ∧ ¬Lat 5 p

def toReal (p : Point) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem Lat.of_dvd {k l : ℤ} (h : k ∣ l) {p : Point} (hp : Lat l p) : Lat k p :=
  ⟨h.trans hp.1, h.trans hp.2⟩

theorem Lat.add {k : ℤ} {p q : Point} (hp : Lat k p) (hq : Lat k q) : Lat k (p + q) :=
  ⟨dvd_add hp.1 hq.1, dvd_add hp.2 hq.2⟩

theorem Lat.sub {k : ℤ} {p q : Point} (hp : Lat k p) (hq : Lat k q) : Lat k (p - q) :=
  ⟨dvd_sub hp.1 hq.1, dvd_sub hp.2 hq.2⟩

theorem Lat.self_smul (k : ℤ) (p : Point) : Lat k (k • p) := by
  constructor
  · change k ∣ k * p.1
    exact ⟨p.1, rfl⟩
  · change k ∣ k * p.2
    exact ⟨p.2, rfl⟩

@[simp] theorem toReal_add (p q : Point) : toReal (p + q) = toReal p + toReal q := by
  ext <;> simp [toReal]

@[simp] theorem toReal_sub (p q : Point) : toReal (p - q) = toReal p - toReal q := by
  ext <;> simp [toReal]

@[simp] theorem toReal_smul (k : ℤ) (p : Point) :
    toReal (k • p) = (k : ℝ) • toReal p := by
  ext <;> simp [toReal]

theorem exists_screen_of_lat {k : ℤ} (hk : 6 ≤ k) {r b : Point}
    (hr : Lat 5 r) (hd : Lat k (b - r)) (hne : b - r ≠ 0) :
    ∃ q : Point, Lat 5 q ∧ q ≠ r ∧ q ≠ b ∧
      toReal q ∈ openSegment ℝ (toReal r) (toReal b) := by
  have hkpos : 0 < k := by omega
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
  let q : Point := r + (5 : ℤ) • u
  have hqred : Lat 5 q := Lat.add hr (Lat.self_smul 5 u)
  have hqr : q ≠ r := by
    intro hqr
    have h5u : (5 : ℤ) • u = 0 := by
      apply add_left_cancel (a := r)
      simpa [q] using hqr
    rcases smul_eq_zero.mp h5u with h | h
    · norm_num at h
    · exact hu0 h
  have hb_eq : b = r + k • u := by
    rw [hu]
    abel
  have hqb : q ≠ b := by
    intro hqb
    have hku : (5 : ℤ) • u = k • u := by
      apply add_left_cancel (a := r)
      simpa [q, hb_eq] using hqb
    have hsub : (5 - k) • u = 0 := by
      rw [sub_smul, hku, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · omega
    · exact hu0 h
  have hkRpos : (0 : ℝ) < k := Int.cast_pos.mpr hkpos
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkRpos
  have ht0 : 0 < (5 : ℝ) / k := div_pos (by norm_num) hkRpos
  have ht1 : (5 : ℝ) / k < 1 := by
    rw [div_lt_one hkRpos]
    simpa using (Int.cast_lt (R := ℝ)).mpr (show (5 : ℤ) < k by omega)
  have hEq : toReal q = AffineMap.lineMap (toReal r) (toReal b) ((5 : ℝ) / k) := by
    rw [AffineMap.lineMap_apply_module', hb_eq]
    simp only [q, toReal_add, toReal_smul]
    rw [add_sub_cancel_left, smul_smul]
    have htk : (5 : ℝ) / k * (k : ℝ) = 5 := by field_simp
    rw [htk]
    abel
  refine ⟨q, hqred, hqr, hqb, ?_⟩
  rw [hEq]
  exact lineMap_mem_openSegment ℝ (toReal r) (toReal b) ⟨ht0, ht1⟩

theorem candidate_sub {r b : Point} (hr : Lat 210 r) (hb : Candidate b) :
    (Lat 6 (b - r) ∨ Lat 7 (b - r)) ∧ b - r ≠ 0 := by
  have hr5 : Lat 5 r := Lat.of_dvd (by norm_num) hr
  have hbr : b ≠ r := by
    intro h
    subst b
    exact hb.2 hr5
  refine ⟨?_, sub_ne_zero.mpr hbr⟩
  rcases hb.1 with h6 | h7
  · exact Or.inl (Lat.sub h6 (Lat.of_dvd (by norm_num) hr))
  · exact Or.inr (Lat.sub h7 (Lat.of_dvd (by norm_num) hr))

theorem exists_red_screen {r b : Point} (hr : Lat 210 r) (hb : Candidate b) :
    ∃ q : Point, Lat 5 q ∧ q ≠ r ∧ q ≠ b ∧
      toReal q ∈ openSegment ℝ (toReal r) (toReal b) := by
  obtain ⟨hd, hne⟩ := candidate_sub hr hb
  have hr5 : Lat 5 r := Lat.of_dvd (by norm_num) hr
  rcases hd with h6 | h7
  · exact exists_screen_of_lat (by norm_num) hr5 h6 hne
  · exact exists_screen_of_lat (by norm_num) hr5 h7 hne

def DisjointMatchedSegments (m : Point → Point) (r s : Point) : Prop :=
  Disjoint (segment ℝ (toReal r) (toReal (m r)))
    (segment ℝ (toReal s) (toReal (m s)))

theorem no_planar_matching_of_candidate_subset {B : Set Point}
    (hB : ∀ b ∈ B, Candidate b) (m : Point → Point)
    (hm : ∀ r, Lat 5 r → m r ∈ B)
    (hdisj : ∀ r s, Lat 5 r → Lat 5 s → r ≠ s →
      DisjointMatchedSegments m r s) : False := by
  let r : Point := (0, 0)
  have hr210 : Lat 210 r := by simp [Lat, r]
  have hr5 : Lat 5 r := Lat.of_dvd (by norm_num) hr210
  have hmr : Candidate (m r) := hB (m r) (hm r hr5)
  obtain ⟨q, hq5, hqr, hqb, hqopen⟩ := exists_red_screen hr210 hmr
  have hd := hdisj r q hr5 hq5 (Ne.symm hqr)
  have hqmem : toReal q ∈ segment ℝ (toReal r) (toReal (m r)) :=
    openSegment_subset_segment ℝ (toReal r) (toReal (m r)) hqopen
  have hqself : toReal q ∈ segment ℝ (toReal q) (toReal (m q)) :=
    left_mem_segment ℝ (toReal q) (toReal (m q))
  exact Set.disjoint_left.mp hd hqmem hqself

end KiwiLean.S0605
