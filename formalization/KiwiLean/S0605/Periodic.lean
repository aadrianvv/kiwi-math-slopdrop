module

public import KiwiLean.S0605.Lattice
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace KiwiLean.S0605

abbrev Residue := Fin 210 × Fin 210

instance (k : ℤ) (p : Point) : Decidable (Lat k p) := by
  unfold Lat
  infer_instance

instance (p : Point) : Decidable (Candidate p) := by
  unfold Candidate
  infer_instance

def residuePoint (r : Residue) : Point := ((r.1.val : ℤ), (r.2.val : ℤ))

def redResidues : Finset Residue :=
  Finset.univ.filter fun r => Lat 5 (residuePoint r)

def candidateResidues : Finset Residue :=
  Finset.univ.filter fun r => Candidate (residuePoint r)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem card_redResidues : redResidues.card = 1764 := by
  decide +kernel

theorem card_candidateResidues : candidateResidues.card = 2016 := by
  decide +kernel

theorem exists_blueResidues :
    ∃ B : Finset Residue, B ⊆ candidateResidues ∧ B.card = redResidues.card := by
  apply Finset.exists_subset_card_eq
  rw [card_redResidues, card_candidateResidues]
  norm_num

def PeriodicBlue (B : Finset Residue) : Set Point :=
  {p | ∃ r ∈ B, ∃ k : Point, p = residuePoint r + 210 • k}

theorem lat_add_period_iff {k : ℤ} (hk : k ∣ 210) (p q : Point) :
    Lat k (p + 210 • q) ↔ Lat k p := by
  constructor
  · intro h
    have hq : Lat k (210 • q) := Lat.of_dvd hk (Lat.self_smul 210 q)
    have hsub := Lat.sub h hq
    simpa using hsub
  · intro h
    exact Lat.add h (Lat.of_dvd hk (Lat.self_smul 210 q))

theorem candidate_add_period_iff (p q : Point) :
    Candidate (p + 210 • q) ↔ Candidate p := by
  unfold Candidate
  rw [lat_add_period_iff (by norm_num : (6 : ℤ) ∣ 210),
    lat_add_period_iff (by norm_num : (7 : ℤ) ∣ 210),
    lat_add_period_iff (by norm_num : (5 : ℤ) ∣ 210)]

theorem candidate_of_mem_periodicBlue {B : Finset Residue}
    (hB : B ⊆ candidateResidues) {p : Point} (hp : p ∈ PeriodicBlue B) : Candidate p := by
  obtain ⟨r, hr, k, rfl⟩ := hp
  have hr' : Candidate (residuePoint r) := by
    have := hB hr
    simpa [candidateResidues] using this
  exact (candidate_add_period_iff (residuePoint r) k).mpr hr'

def TranslatedDisjointMatchedSegments (z : ℝ × ℝ) (m : Point → Point) (r s : Point) : Prop :=
  Disjoint (segment ℝ (z + toReal r) (z + toReal (m r)))
    (segment ℝ (z + toReal s) (z + toReal (m s)))

theorem no_planar_matching_translated {B : Set Point} (z : ℝ × ℝ)
    (hB : ∀ b ∈ B, Candidate b) (m : Point → Point)
    (hm : ∀ r, Lat 5 r → m r ∈ B)
    (hdisj : ∀ r s, Lat 5 r → Lat 5 s → r ≠ s →
      TranslatedDisjointMatchedSegments z m r s) : False := by
  let r : Point := (0, 0)
  have hr210 : Lat 210 r := by simp [Lat, r]
  have hr5 : Lat 5 r := Lat.of_dvd (by norm_num) hr210
  have hmr : Candidate (m r) := hB (m r) (hm r hr5)
  obtain ⟨q, hq5, hqr, hqb, hqopen⟩ := exists_red_screen hr210 hmr
  have hd := hdisj r q hr5 hq5 (Ne.symm hqr)
  rw [TranslatedDisjointMatchedSegments] at hd
  have hqmem : toReal q ∈ segment ℝ (toReal r) (toReal (m r)) :=
    openSegment_subset_segment ℝ (toReal r) (toReal (m r)) hqopen
  apply Set.disjoint_left.mp hd
  · exact (mem_segment_translate ℝ z).mpr hqmem
  · exact left_mem_segment ℝ (z + toReal q) (z + toReal (m q))

abbrev RealPoint := ℝ × ℝ

def translatedPoint (z : RealPoint) (p : Point) : RealPoint := z + toReal p

def TranslatedRed (z : RealPoint) : Set RealPoint :=
  translatedPoint z '' {p | Lat 5 p}

def TranslatedBlue (z : RealPoint) (B : Finset Residue) : Set RealPoint :=
  translatedPoint z '' PeriodicBlue B

def PlanarRedMatching (R B : Set RealPoint) (m : RealPoint → RealPoint) : Prop :=
  (∀ x ∈ R, m x ∈ B) ∧
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Disjoint (segment ℝ x (m x)) (segment ℝ y (m y))

theorem toReal_injective {p q : Point} (h : toReal p = toReal q) : p = q := by
  apply Prod.ext
  · have h1 := congrArg (fun x : ℝ × ℝ => x.1) h
    change (p.1 : ℝ) = (q.1 : ℝ) at h1
    exact_mod_cast h1
  · have h2 := congrArg (fun x : ℝ × ℝ => x.2) h
    change (p.2 : ℝ) = (q.2 : ℝ) at h2
    exact_mod_cast h2

theorem not_planarRedMatching_translatedPeriodicBlue {B : Finset Residue}
    (hB : B ⊆ candidateResidues) (z : RealPoint) (m : RealPoint → RealPoint) :
    PlanarRedMatching (TranslatedRed z) (TranslatedBlue z B) m → False := by
  rintro ⟨hmRed, hdisj⟩
  have hex : ∀ r : Point, Lat 5 r →
      ∃ b : Point, b ∈ PeriodicBlue B ∧ m (z + toReal r) = z + toReal b := by
    intro r hr
    have hmem : m (z + toReal r) ∈ TranslatedBlue z B :=
      hmRed _ ⟨r, hr, rfl⟩
    obtain ⟨b, hb, heq⟩ := hmem
    exact ⟨b, hb, heq.symm⟩
  let mInt : Point → Point := fun r =>
    if hr : Lat 5 r then (hex r hr).choose else 0
  have hmIntB : ∀ r, Lat 5 r → mInt r ∈ PeriodicBlue B := by
    intro r hr
    simp only [mInt, dite_eq_left hr]
    exact (hex r hr).choose_spec.1
  have hmIntEq : ∀ r, Lat 5 r → m (z + toReal r) = z + toReal (mInt r) := by
    intro r hr
    simp only [mInt, dite_eq_left hr]
    exact (hex r hr).choose_spec.2
  apply no_planar_matching_translated z
    (fun b hb => candidate_of_mem_periodicBlue hB hb) mInt hmIntB
  intro r s hr hs hrs
  rw [TranslatedDisjointMatchedSegments, ← hmIntEq r hr, ← hmIntEq s hs]
  apply hdisj _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
  intro heq
  apply hrs
  apply toReal_injective
  exact add_left_cancel heq

end KiwiLean.S0605
