module

public import KiwiLean.S0605.Phase
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace KiwiLean.S0605

open MeasureTheory

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

def periodCell : Set RealPoint := Set.Ico 0 6 ×ˢ Set.Ico 0 6

theorem volume_periodCell : volume periodCell = ENNReal.ofReal 36 := by
  rw [periodCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num [ENNReal.ofReal_mul]

def periodTilingCell (z : RealPoint) (k : Point) : Set RealPoint :=
  translateSet (z + (6 : ℝ) • toReal k) periodCell

def NormalizedIntensityOneAt (z : RealPoint) (S : Set RealPoint) : Prop :=
  ∀ k : Point, (S ∩ periodTilingCell z k).ncard = 36

def intResidue (x : ℤ) : Fin 60 :=
  ⟨(x % 60).toNat, by
    rw [Int.toNat_lt (Int.emod_nonneg _ (by norm_num : (60 : ℤ) ≠ 0))]
    exact Int.emod_lt_of_pos _ (by norm_num)⟩

def pointResidue (p : Point) : CompactResidue := (intResidue p.1, intResidue p.2)

def pointQuotient (p : Point) : Point := (p.1 / 60, p.2 / 60)

theorem compactResiduePoint_injective : Function.Injective compactResiduePoint := by
  intro r s h
  apply Prod.ext
  · apply Fin.ext
    have h1 := congrArg (fun p : Point => p.1) h
    change (r.1.val : ℤ) = (s.1.val : ℤ) at h1
    exact_mod_cast h1
  · apply Fin.ext
    have h2 := congrArg (fun p : Point => p.2) h
    change (r.2.val : ℤ) = (s.2.val : ℤ) at h2
    exact_mod_cast h2

@[simp] theorem compactResiduePoint_pointResidue (p : Point) :
    compactResiduePoint (pointResidue p) = (p.1 % 60, p.2 % 60) := by
  apply Prod.ext <;>
    simp [compactResiduePoint, pointResidue, intResidue,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (60 : ℤ) ≠ 0))]

theorem decompose_point (p : Point) :
    p = compactResiduePoint (pointResidue p) + (60 : ℤ) • pointQuotient p := by
  apply Prod.ext
  · rw [compactResiduePoint_pointResidue]
    change p.1 = p.1 % 60 + 60 * (p.1 / 60)
    exact (Int.emod_add_mul_ediv p.1 60).symm
  · rw [compactResiduePoint_pointResidue]
    change p.2 = p.2 % 60 + 60 * (p.2 / 60)
    exact (Int.emod_add_mul_ediv p.2 60).symm

theorem compactResiduePoint_bounds (r : CompactResidue) :
    0 ≤ (compactResiduePoint r).1 ∧ (compactResiduePoint r).1 < 60 ∧
      0 ≤ (compactResiduePoint r).2 ∧ (compactResiduePoint r).2 < 60 := by
  refine ⟨by simp [compactResiduePoint], ?_, by simp [compactResiduePoint], ?_⟩
  · change (r.1.val : ℤ) < 60
    exact_mod_cast r.1.isLt
  · change (r.2.val : ℤ) < 60
    exact_mod_cast r.2.isLt

theorem inv10_mul_nonneg_iff (x : ℝ) : 0 ≤ (10 : ℝ)⁻¹ * x ↔ 0 ≤ x := by
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (10 : ℝ) by norm_num)
    norm_num [mul_assoc] at h'
    exact h'
  · intro h
    exact mul_nonneg (by norm_num) h

theorem inv10_mul_lt_six_iff (x : ℝ) : (10 : ℝ)⁻¹ * x < 6 ↔ x < 60 := by
  constructor
  · intro h
    have h' := mul_lt_mul_of_pos_left h (show 0 < (10 : ℝ) by norm_num)
    rw [← mul_assoc] at h'
    norm_num at h'
    exact h'
  · intro h
    have h' := mul_lt_mul_of_pos_left h (show 0 < (10 : ℝ)⁻¹ by norm_num)
    norm_num [mul_assoc] at h'
    simpa [one_div] using h'

@[simp] theorem scaledPoint_mem_periodCell_iff {p : Point} :
    scaledPoint p ∈ periodCell ↔
      0 ≤ p.1 ∧ p.1 < 60 ∧ 0 ≤ p.2 ∧ p.2 < 60 := by
  simp only [periodCell, Set.mem_prod, Set.mem_Ico, scaledPoint, toReal,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [inv10_mul_nonneg_iff, inv10_mul_lt_six_iff, inv10_mul_nonneg_iff,
    inv10_mul_lt_six_iff]
  norm_num
  constructor
  · rintro ⟨⟨hx0, hx60⟩, hy0, hy60⟩
    exact ⟨by exact_mod_cast hx0, by exact_mod_cast hx60,
      by exact_mod_cast hy0, by exact_mod_cast hy60⟩
  · rintro ⟨hx0, hx60, hy0, hy60⟩
    exact ⟨⟨by exact_mod_cast hx0, by exact_mod_cast hx60⟩,
      by exact_mod_cast hy0, by exact_mod_cast hy60⟩

def cellResidues (C : Point → Prop) [DecidablePred C] : Finset CompactResidue :=
  Finset.univ.filter fun r => C (compactResiduePoint r)

theorem cell_eq_image_residues (C : Point → Prop) [DecidablePred C]
    (hper : ∀ p q, C (p + (60 : ℤ) • q) ↔ C p) :
    {p | C p ∧ scaledPoint p ∈ periodCell} =
      compactResiduePoint '' ↑(cellResidues C) := by
  ext p
  constructor
  · rintro ⟨hpC, hpCell⟩
    have hpBounds := scaledPoint_mem_periodCell_iff.mp hpCell
    let r := pointResidue p
    let q := pointQuotient p
    have hdecomp : p = compactResiduePoint r + (60 : ℤ) • q := decompose_point p
    have hrBounds := compactResiduePoint_bounds r
    have hq1 : q.1 = 0 := by
      dsimp [q, pointQuotient]
      have h := congrArg (fun z : Point => z.1) hdecomp
      dsimp [r] at h
      omega
    have hq2 : q.2 = 0 := by
      dsimp [q, pointQuotient]
      have h := congrArg (fun z : Point => z.2) hdecomp
      dsimp [r] at h
      omega
    have hq : q = 0 := by
      apply Prod.ext <;> assumption
    have hpEq : p = compactResiduePoint r := by
      rw [hdecomp, hq]
      simp
    refine ⟨r, ?_, hpEq.symm⟩
    have hCr : C (compactResiduePoint r + (60 : ℤ) • q) := hdecomp ▸ hpC
    have hrC : C (compactResiduePoint r) := (hper _ _).mp hCr
    simpa [cellResidues] using hrC
  · rintro ⟨r, hr, rfl⟩
    have hrC : C (compactResiduePoint r) := by
      simpa [cellResidues] using hr
    refine ⟨hrC, scaledPoint_mem_periodCell_iff.mpr ?_⟩
    exact compactResiduePoint_bounds r

theorem ncard_scaled_cell (C : Point → Prop) [DecidablePred C]
    (hper : ∀ p q, C (p + (60 : ℤ) • q) ↔ C p) :
    (scaledPoint '' {p | C p} ∩ periodCell).ncard = (cellResidues C).card := by
  rw [← Set.image_inter_preimage, Set.ncard_image_of_injective _ scaledPoint_injective]
  change ({p | C p ∧ scaledPoint p ∈ periodCell}).ncard = (cellResidues C).card
  rw [cell_eq_image_residues C hper,
    Set.ncard_image_of_injective _ compactResiduePoint_injective,
    Set.ncard_coe_finset]

theorem mem_periodCell_iff {x : RealPoint} :
    x ∈ periodCell ↔ (0 ≤ x.1 ∧ x.1 < 6) ∧ (0 ≤ x.2 ∧ x.2 < 6) := by
  simp only [periodCell, Set.mem_prod, Set.mem_Ico]

theorem mem_periodTilingCell_iff {z : RealPoint} {k : Point} {x : RealPoint} :
    x ∈ periodTilingCell z k ↔ x - (z + (6 : ℝ) • toReal k) ∈ periodCell := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [add_sub_cancel_left] using hy
  · intro h
    exact ⟨x - (z + (6 : ℝ) • toReal k), h, by abel⟩

theorem mem_periodTilingCell_bounds {z : RealPoint} {k : Point} {x : RealPoint} :
    x ∈ periodTilingCell z k ↔
      (0 ≤ (x - (z + (6 : ℝ) • toReal k)).1 ∧
        (x - (z + (6 : ℝ) • toReal k)).1 < 6) ∧
      (0 ≤ (x - (z + (6 : ℝ) • toReal k)).2 ∧
        (x - (z + (6 : ℝ) • toReal k)).2 < 6) := by
  rw [mem_periodTilingCell_iff, mem_periodCell_iff]

theorem sub_six_floor_mem_Ico (u : ℝ) :
    u - 6 * (⌊u / 6⌋ : ℝ) ∈ Set.Ico 0 6 := by
  have h0 := Int.fract_nonneg (u / 6)
  have h1 := Int.fract_lt_one (u / 6)
  have h := Int.floor_add_fract (u / 6)
  have h' := congrArg (fun y : ℝ => 6 * y) h
  have h6eq : 6 * (u / 6) = u := by field_simp
  rw [h6eq] at h'
  have hu : u - 6 * (⌊u / 6⌋ : ℝ) = 6 * Int.fract (u / 6) := by
    linarith
  rw [hu]
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (by norm_num) h0
  · nlinarith [h1]

theorem periodTiling_cover (z x : RealPoint) : ∃ k : Point, x ∈ periodTilingCell z k := by
  let k : Point := (⌊(x.1 - z.1) / 6⌋, ⌊(x.2 - z.2) / 6⌋)
  refine ⟨k, mem_periodTilingCell_bounds.mpr ?_⟩
  have h1 := sub_six_floor_mem_Ico (x.1 - z.1)
  have h2 := sub_six_floor_mem_Ico (x.2 - z.2)
  have e1 : (x - (z + (6 : ℝ) • toReal k)).1 =
      (x.1 - z.1) - 6 * (⌊(x.1 - z.1) / 6⌋ : ℝ) := by
    simp only [k, toReal, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  have e2 : (x - (z + (6 : ℝ) • toReal k)).2 =
      (x.2 - z.2) - 6 * (⌊(x.2 - z.2) / 6⌋ : ℝ) := by
    simp only [k, toReal, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem eq_of_mem_periodTilingCell {z : RealPoint} {k l : Point} {x : RealPoint}
    (hk : x ∈ periodTilingCell z k) (hl : x ∈ periodTilingCell z l) : k = l := by
  have hk' := mem_periodTilingCell_bounds.mp hk
  have hl' := mem_periodTilingCell_bounds.mp hl
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, toReal, smul_eq_mul] at hk' hl'
  apply Prod.ext
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcast : (k.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by
        exact_mod_cast (show k.1 + 1 ≤ l.1 by omega)
      linarith [hk'.1.1, hk'.1.2, hl'.1.1, hl'.1.2]
    · have hcast : (l.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by
        exact_mod_cast (show l.1 + 1 ≤ k.1 by omega)
      linarith [hk'.1.1, hk'.1.2, hl'.1.1, hl'.1.2]
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcast : (k.2 : ℝ) + 1 ≤ (l.2 : ℝ) := by
        exact_mod_cast (show k.2 + 1 ≤ l.2 by omega)
      linarith [hk'.2.1, hk'.2.2, hl'.2.1, hl'.2.2]
    · have hcast : (l.2 : ℝ) + 1 ≤ (k.2 : ℝ) := by
        exact_mod_cast (show l.2 + 1 ≤ k.2 by omega)
      linarith [hk'.2.1, hk'.2.2, hl'.2.1, hl'.2.2]

theorem periodTilingCell_disjoint (z : RealPoint) {k l : Point} (hkl : k ≠ l) :
    Disjoint (periodTilingCell z k) (periodTilingCell z l) := by
  refine Set.disjoint_left.mpr ?_
  intro x hk hl
  exact hkl (eq_of_mem_periodTilingCell hk hl)

theorem periodTilingCell_pairwise (z : RealPoint) :
    Set.PairwiseDisjoint Set.univ (periodTilingCell z) := by
  intro k _ l _ hkl
  exact periodTilingCell_disjoint z hkl

@[simp] theorem normalizedRed_zero :
    NormalizedRed 0 = scaledPoint '' {p | Lat 10 p} := by
  ext x
  simp [NormalizedRed, CompactRed]

@[simp] theorem normalizedBlue_zero :
    NormalizedBlue 0 = scaledPoint '' {p | CompactCandidate p} := by
  ext x
  simp [NormalizedBlue, CompactBlue]

theorem ncard_normalizedRed_zero : (NormalizedRed 0 ∩ periodCell).ncard = 36 := by
  rw [normalizedRed_zero, ncard_scaled_cell (fun p => Lat 10 p)
    (fun p q => lat_add_sixty_iff (by norm_num : (10 : ℤ) ∣ 60) p q)]
  change compactRedResidues.card = 36
  exact card_compactRedResidues

theorem ncard_normalizedBlue_zero : (NormalizedBlue 0 ∩ periodCell).ncard = 36 := by
  rw [normalizedBlue_zero, ncard_scaled_cell CompactCandidate compactCandidate_add_sixty_iff]
  change compactBlueResidues.card = 36
  exact card_compactBlueResidues

theorem translateSet_inter (t : RealPoint) (S T : Set RealPoint) :
    translateSet t S ∩ translateSet t T = translateSet t (S ∩ T) := by
  change (fun x => t + x) '' S ∩ (fun x => t + x) '' T = (fun x => t + x) '' (S ∩ T)
  rw [Set.image_inter (add_right_injective t)]

theorem ncard_periodTilingCell_of_zero (X : RealPoint → Set RealPoint)
    (hzero : (X 0 ∩ periodCell).ncard = 36)
    (hadd : ∀ z t, X (z + t) = translateSet t (X z))
    (hper : ∀ z k, X (z + (6 : ℝ) • toReal k) = X z) (z : RealPoint) (k : Point) :
    (X z ∩ periodTilingCell z k).ncard = 36 := by
  have hproc : X z = translateSet (z + (6 : ℝ) • toReal k) (X 0) := by
    calc
      X z = X (z + (6 : ℝ) • toReal k) := (hper z k).symm
      _ = translateSet (z + (6 : ℝ) • toReal k) (X 0) := by
        simpa using hadd 0 (z + (6 : ℝ) • toReal k)
  rw [hproc]
  change (translateSet (z + (6 : ℝ) • toReal k) (X 0) ∩
    translateSet (z + (6 : ℝ) • toReal k) periodCell).ncard = 36
  rw [translateSet_inter]
  change ((fun x => (z + (6 : ℝ) • toReal k) + x) '' (X 0 ∩ periodCell)).ncard = 36
  rw [Set.ncard_image_of_injective _ (add_right_injective _)]
  exact hzero

theorem normalizedRed_intensity_one (z : RealPoint) :
    NormalizedIntensityOneAt z (NormalizedRed z) := by
  intro k
  exact ncard_periodTilingCell_of_zero NormalizedRed ncard_normalizedRed_zero
    normalizedRed_add normalizedRed_add_period z k

theorem normalizedBlue_intensity_one (z : RealPoint) :
    NormalizedIntensityOneAt z (NormalizedBlue z) := by
  intro k
  exact ncard_periodTilingCell_of_zero NormalizedBlue ncard_normalizedBlue_zero
    normalizedBlue_add normalizedBlue_add_period z k

theorem jointProcess_intensity_one (φ : Phase) :
    NormalizedIntensityOneAt (phasePoint φ) (JointProcess φ).1 ∧
      NormalizedIntensityOneAt (phasePoint φ) (JointProcess φ).2 := by
  exact ⟨normalizedRed_intensity_one (phasePoint φ), normalizedBlue_intensity_one (phasePoint φ)⟩

end

end KiwiLean.S0605
