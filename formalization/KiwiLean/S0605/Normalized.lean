module

public import KiwiLean.S0605.Compact

@[expose] public section

namespace KiwiLean.S0605

noncomputable section

def scaledPoint (p : Point) : RealPoint := (10 : ℝ)⁻¹ • toReal p

def NormalizedRed (z : RealPoint) : Set RealPoint :=
  (fun p => z + scaledPoint p) '' CompactRed

def NormalizedBlue (z : RealPoint) : Set RealPoint :=
  (fun p => z + scaledPoint p) '' CompactBlue

theorem scaledPoint_injective : Function.Injective scaledPoint := by
  intro p q h
  apply toReal_injective
  have h' := congrArg (fun x : RealPoint => (10 : ℝ) • x) h
  simpa [scaledPoint, smul_smul] using h'

theorem scaledPoint_zero : scaledPoint 0 = 0 := by
  simp [scaledPoint, toReal]

theorem scaled_openSegment {p q : Point} {x : RealPoint}
    (hx : x ∈ openSegment ℝ (toReal p) (toReal q)) :
    (10 : ℝ)⁻¹ • x ∈ openSegment ℝ (scaledPoint p) (scaledPoint q) := by
  rw [openSegment_eq_image_lineMap] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t, ht, ?_⟩
  simp [scaledPoint, AffineMap.lineMap_apply_module', smul_smul]
  module

theorem normalized_screen {b : Point} (hb : CompactCandidate b) (z : RealPoint) :
    ∃ q : Point, Lat 10 q ∧ q ≠ 0 ∧
      z + scaledPoint q ∈ openSegment ℝ (z + scaledPoint 0) (z + scaledPoint b) := by
  obtain ⟨q, hq, hq0, hqb, hqopen⟩ := exists_compact_screen hb
  refine ⟨q, hq, hq0, ?_⟩
  have hs := scaled_openSegment hqopen
  change scaledPoint q ∈ openSegment ℝ (scaledPoint 0) (scaledPoint b) at hs
  exact (mem_openSegment_translate ℝ z).mpr hs

theorem not_planarRedMatching_normalized (z : RealPoint) (m : RealPoint → RealPoint) :
    PlanarRedMatching (NormalizedRed z) (NormalizedBlue z) m → False := by
  rintro ⟨hmRed, hdisj⟩
  have hr0 : z + scaledPoint (0 : Point) ∈ NormalizedRed z := by
    refine ⟨0, ?_, rfl⟩
    simp [CompactRed, Lat]
  have hmem : m (z + scaledPoint (0 : Point)) ∈ NormalizedBlue z := hmRed _ hr0
  obtain ⟨b, hb, heq⟩ := hmem
  obtain ⟨q, hq, hq0, hqopen⟩ := normalized_screen hb z
  have hqmem : z + scaledPoint q ∈ openSegment ℝ (z + scaledPoint 0)
      (m (z + scaledPoint 0)) := by
    rw [← heq]
    exact hqopen
  have hne : z + scaledPoint (0 : Point) ≠ z + scaledPoint q := by
    intro h
    apply hq0
    apply scaledPoint_injective
    exact (add_left_cancel h).symm
  have hrq : z + scaledPoint q ∈ NormalizedRed z := ⟨q, hq, rfl⟩
  have hd := hdisj _ hr0 _ hrq hne
  exact Set.disjoint_left.mp hd
    (openSegment_subset_segment _ _ _ hqmem)
    (left_mem_segment ℝ _ _)

theorem lat_add_sixty_iff {k : ℤ} (hk : k ∣ 60) (p q : Point) :
    Lat k (p + (60 : ℤ) • q) ↔ Lat k p := by
  constructor
  · intro h
    have hq : Lat k ((60 : ℤ) • q) := Lat.of_dvd hk (Lat.self_smul 60 q)
    have hsub := Lat.sub h hq
    simpa using hsub
  · intro h
    exact Lat.add h (Lat.of_dvd hk (Lat.self_smul 60 q))

theorem compactCandidate_add_sixty_iff (p q : Point) :
    CompactCandidate (p + (60 : ℤ) • q) ↔ CompactCandidate p := by
  unfold CompactCandidate
  rw [lat_add_sixty_iff (by norm_num : (12 : ℤ) ∣ 60),
    lat_add_sixty_iff (by norm_num : (15 : ℤ) ∣ 60),
    lat_add_sixty_iff (by norm_num : (10 : ℤ) ∣ 60)]

theorem scaledPoint_add_sixty (p q : Point) :
    scaledPoint (p + (60 : ℤ) • q) = scaledPoint p + (6 : ℝ) • toReal q := by
  unfold scaledPoint
  rw [toReal_add, toReal_smul]
  simp only [smul_add, smul_smul]
  norm_num

theorem scaledPoint_sub_sixty (p q : Point) :
    scaledPoint (p - (60 : ℤ) • q) = scaledPoint p - (6 : ℝ) • toReal q := by
  unfold scaledPoint
  rw [toReal_sub, toReal_smul]
  simp only [smul_sub, smul_smul]
  norm_num

theorem normalizedRed_add_period (z : RealPoint) (q : Point) :
    NormalizedRed (z + (6 : ℝ) • toReal q) = NormalizedRed z := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Lat 10 p at hp
    refine ⟨p + (60 : ℤ) • q, (lat_add_sixty_iff (by norm_num : (10 : ℤ) ∣ 60) p q).mpr hp, ?_⟩
    dsimp only
    rw [scaledPoint_add_sixty]
    abel
  · rintro ⟨p, hp, rfl⟩
    change Lat 10 p at hp
    refine ⟨p - (60 : ℤ) • q, ?_, ?_⟩
    · apply (lat_add_sixty_iff (by norm_num : (10 : ℤ) ∣ 60) (p - (60 : ℤ) • q) q).mp
      simpa using hp
    · dsimp only
      rw [scaledPoint_sub_sixty]
      abel

theorem normalizedBlue_add_period (z : RealPoint) (q : Point) :
    NormalizedBlue (z + (6 : ℝ) • toReal q) = NormalizedBlue z := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change CompactCandidate p at hp
    refine ⟨p + (60 : ℤ) • q, (compactCandidate_add_sixty_iff p q).mpr hp, ?_⟩
    dsimp only
    rw [scaledPoint_add_sixty]
    abel
  · rintro ⟨p, hp, rfl⟩
    change CompactCandidate p at hp
    refine ⟨p - (60 : ℤ) • q, ?_, ?_⟩
    · apply (compactCandidate_add_sixty_iff (p - (60 : ℤ) • q) q).mp
      simpa using hp
    · dsimp only
      rw [scaledPoint_sub_sixty]
      abel

def translateSet (t : RealPoint) (S : Set RealPoint) : Set RealPoint :=
  (fun x => t + x) '' S

theorem normalizedRed_add (z t : RealPoint) :
    NormalizedRed (z + t) = translateSet t (NormalizedRed z) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨z + scaledPoint p, ⟨p, hp, rfl⟩, by dsimp only; ac_rfl⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by dsimp only; ac_rfl⟩

theorem normalizedBlue_add (z t : RealPoint) :
    NormalizedBlue (z + t) = translateSet t (NormalizedBlue z) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨z + scaledPoint p, ⟨p, hp, rfl⟩, by dsimp only; ac_rfl⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by dsimp only; ac_rfl⟩

theorem normalizedPoint_injective (z : RealPoint) :
    Function.Injective (fun p => z + scaledPoint p) := by
  intro p q h
  exact scaledPoint_injective (add_left_cancel h)

theorem normalizedRedBlue_disjoint (z : RealPoint) :
    Disjoint (NormalizedRed z) (NormalizedBlue z) := by
  refine Set.disjoint_left.mpr ?_
  intro x hxR hxB
  obtain ⟨p, hp, rfl⟩ := hxR
  obtain ⟨q, hq, heq⟩ := hxB
  have hpq : q = p := scaledPoint_injective (add_left_cancel heq)
  subst p
  change Lat 10 q at hp
  change CompactCandidate q at hq
  exact hq.2 hp

end

end KiwiLean.S0605
