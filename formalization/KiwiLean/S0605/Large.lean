module

public import KiwiLean.S0605.Intensity
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace KiwiLean.S0605

open MeasureTheory Filter
open scoped Topology

noncomputable section

local instance realPointVolumeLeftInvariant :
    Measure.IsAddLeftInvariant (volume : Measure RealPoint) := by
  change Measure.IsAddLeftInvariant ((volume : Measure ℝ).prod volume)
  infer_instance

theorem mem_translateSet_iff {t x : RealPoint} {S : Set RealPoint} :
    x ∈ translateSet t S ↔ x - t ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [add_sub_cancel_left] using hy
  · intro h
    exact ⟨x - t, h, by abel⟩

theorem volume_translateSet (t : RealPoint) (S : Set RealPoint) :
    volume (translateSet t S) = volume S := by
  have hset : translateSet t S = (fun x => -t + x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨-t + x, h, by abel⟩
  rw [hset]
  exact measure_preimage_add volume (-t) S

theorem volume_periodTilingCell (z : RealPoint) (k : Point) :
    volume (periodTilingCell z k) = ENNReal.ofReal 36 := by
  rw [periodTilingCell, volume_translateSet, volume_periodCell]

def largeSquare (z : RealPoint) (N : ℕ) : Set RealPoint :=
  translateSet z (Set.Ico 0 (6 * (N : ℝ)) ×ˢ Set.Ico 0 (6 * (N : ℝ)))

theorem mem_largeSquare_iff {z x : RealPoint} {N : ℕ} :
    x ∈ largeSquare z N ↔
      (0 ≤ (x - z).1 ∧ (x - z).1 < 6 * (N : ℝ)) ∧
      (0 ≤ (x - z).2 ∧ (x - z).2 < 6 * (N : ℝ)) := by
  rw [largeSquare, mem_translateSet_iff]
  simp only [Set.mem_prod, Set.mem_Ico]

theorem volume_largeSquare (z : RealPoint) (N : ℕ) :
    volume (largeSquare z N) = ENNReal.ofReal (36 * (N : ℝ) ^ 2) := by
  rw [largeSquare, volume_translateSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico]
  rw [show 6 * (N : ℝ) - 0 = 6 * (N : ℝ) by ring]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * (N : ℝ))]
  congr 1
  ring

def finPoint {N : ℕ} (k : Fin N × Fin N) : Point := ((k.1.val : ℤ), (k.2.val : ℤ))

theorem finPoint_injective {N : ℕ} : Function.Injective (@finPoint N) := by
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

def bigPeriodCell (z : RealPoint) (N : ℕ) : Set RealPoint :=
  ⋃ k : Fin N × Fin N, periodTilingCell z (finPoint k)

def floorPoint (z x : RealPoint) : Point :=
  (⌊(x.1 - z.1) / 6⌋, ⌊(x.2 - z.2) / 6⌋)

theorem mem_periodTilingCell_floorPoint (z x : RealPoint) :
    x ∈ periodTilingCell z (floorPoint z x) := by
  refine mem_periodTilingCell_bounds.mpr ?_
  have h1 := sub_six_floor_mem_Ico (x.1 - z.1)
  have h2 := sub_six_floor_mem_Ico (x.2 - z.2)
  have e1 : (x - (z + (6 : ℝ) • toReal (floorPoint z x))).1 =
      (x.1 - z.1) - 6 * (⌊(x.1 - z.1) / 6⌋ : ℝ) := by
    simp only [floorPoint, toReal, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  have e2 : (x - (z + (6 : ℝ) • toReal (floorPoint z x))).2 =
      (x.2 - z.2) - 6 * (⌊(x.2 - z.2) / 6⌋ : ℝ) := by
    simp only [floorPoint, toReal, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem bigPeriodCell_eq_largeSquare (z : RealPoint) (N : ℕ) :
    bigPeriodCell z N = largeSquare z N := by
  ext x
  constructor
  · intro hx
    rw [bigPeriodCell, Set.mem_iUnion] at hx
    obtain ⟨r, hr⟩ := hx
    have hb := mem_periodTilingCell_bounds.mp hr
    rw [mem_largeSquare_iff]
    simp only [finPoint, toReal, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hb ⊢
    have hr1succZ : (r.1.val : ℤ) + 1 ≤ (N : ℤ) := by omega
    have hr2succZ : (r.2.val : ℤ) + 1 ≤ (N : ℤ) := by omega
    have hr1succ : ((r.1.val : ℤ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr1succZ
    have hr2succ : ((r.2.val : ℤ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr2succZ
    have hr1nonneg : 0 ≤ ((r.1.val : ℤ) : ℝ) := by positivity
    have hr2nonneg : 0 ≤ ((r.2.val : ℤ) : ℝ) := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hb.1.1]
    · nlinarith [hb.1.2, hr1succ]
    · linarith [hb.2.1]
    · nlinarith [hb.2.2, hr2succ]
  · intro hx
    have hb := mem_largeSquare_iff.mp hx
    simp only [Prod.fst_sub, Prod.snd_sub] at hb
    let k := floorPoint z x
    have hk : x ∈ periodTilingCell z k := mem_periodTilingCell_floorPoint z x
    have hk1nonneg : 0 ≤ k.1 := by
      dsimp [k, floorPoint]
      exact Int.floor_nonneg.mpr (div_nonneg hb.1.1 (by norm_num))
    have hk2nonneg : 0 ≤ k.2 := by
      dsimp [k, floorPoint]
      exact Int.floor_nonneg.mpr (div_nonneg hb.2.1 (by norm_num))
    have hk1N : k.1 < (N : ℤ) := by
      dsimp [k, floorPoint]
      apply Int.floor_lt.mpr
      have h : (x.1 - z.1) / 6 < (N : ℝ) := by linarith [hb.1.2]
      exact_mod_cast h
    have hk2N : k.2 < (N : ℤ) := by
      dsimp [k, floorPoint]
      apply Int.floor_lt.mpr
      have h : (x.2 - z.2) / 6 < (N : ℝ) := by linarith [hb.2.2]
      exact_mod_cast h
    let r1 : Fin N := ⟨k.1.toNat, by
      rw [Int.toNat_lt hk1nonneg]
      exact hk1N⟩
    let r2 : Fin N := ⟨k.2.toNat, by
      rw [Int.toNat_lt hk2nonneg]
      exact hk2N⟩
    have hfr : finPoint (r1, r2) = k := by
      apply Prod.ext
      · simp [finPoint, r1, Int.toNat_of_nonneg hk1nonneg]
      · simp [finPoint, r2, Int.toNat_of_nonneg hk2nonneg]
    rw [bigPeriodCell, Set.mem_iUnion]
    exact ⟨(r1, r2), hfr ▸ hk⟩

theorem ncard_inter_bigPeriodCell (S : Set RealPoint) (z : RealPoint) (N : ℕ)
    (hcount : ∀ k : Point, (S ∩ periodTilingCell z k).ncard = 36) :
    (S ∩ bigPeriodCell z N).ncard = 36 * N ^ 2 := by
  rw [bigPeriodCell, Set.inter_iUnion, Set.ncard_iUnion_of_finite]
  · rw [finsum_eq_sum_of_fintype]
    simp [hcount, pow_two, Nat.mul_comm]
  · intro r
    exact Set.finite_of_ncard_ne_zero (by simp [hcount])
  · intro r1 r2 hne
    have hfin : finPoint r1 ≠ finPoint r2 := fun h => hne (finPoint_injective h)
    have hd := periodTilingCell_disjoint z hfin
    refine Set.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact Set.disjoint_left.mp hd hx1.2 hx2.2

def largeRegionDensity (S : Set RealPoint) (z : RealPoint) (N : ℕ) : ℝ :=
  ((S ∩ largeSquare z N).ncard : ℝ) / (36 * (N : ℝ) ^ 2)

theorem largeRegionDensity_eq_one (S : Set RealPoint) (z : RealPoint) (N : ℕ)
    (hN : 0 < N) (hcount : ∀ k : Point, (S ∩ periodTilingCell z k).ncard = 36) :
    largeRegionDensity S z N = 1 := by
  rw [largeRegionDensity, ← bigPeriodCell_eq_largeSquare z N,
    ncard_inter_bigPeriodCell S z N hcount]
  have hcast : ((36 * N ^ 2 : ℕ) : ℝ) = 36 * (N : ℝ) ^ 2 := by norm_num
  rw [hcast]
  exact div_self (by positivity)

theorem tendsto_largeRegionDensity (S : Set RealPoint) (z : RealPoint)
    (hcount : ∀ k : Point, (S ∩ periodTilingCell z k).ncard = 36) :
    Tendsto (largeRegionDensity S z) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (largeRegionDensity_eq_one S z N hN hcount).symm

theorem normalizedRed_largeRegionDensity (z : RealPoint) (N : ℕ) (hN : 0 < N) :
    largeRegionDensity (NormalizedRed z) z N = 1 := by
  exact largeRegionDensity_eq_one (NormalizedRed z) z N hN (normalizedRed_intensity_one z)

theorem normalizedBlue_largeRegionDensity (z : RealPoint) (N : ℕ) (hN : 0 < N) :
    largeRegionDensity (NormalizedBlue z) z N = 1 := by
  exact largeRegionDensity_eq_one (NormalizedBlue z) z N hN (normalizedBlue_intensity_one z)

theorem tendsto_normalizedRed_largeRegionDensity (z : RealPoint) :
    Tendsto (largeRegionDensity (NormalizedRed z) z) atTop (𝓝 1) := by
  exact tendsto_largeRegionDensity (NormalizedRed z) z (normalizedRed_intensity_one z)

theorem tendsto_normalizedBlue_largeRegionDensity (z : RealPoint) :
    Tendsto (largeRegionDensity (NormalizedBlue z) z) atTop (𝓝 1) := by
  exact tendsto_largeRegionDensity (NormalizedBlue z) z (normalizedBlue_intensity_one z)

theorem jointProcess_largeRegion_intensity (φ : Phase) :
    Tendsto (largeRegionDensity (JointProcess φ).1 (phasePoint φ)) atTop (𝓝 1) ∧
      Tendsto (largeRegionDensity (JointProcess φ).2 (phasePoint φ)) atTop (𝓝 1) := by
  exact ⟨tendsto_normalizedRed_largeRegionDensity (phasePoint φ),
    tendsto_normalizedBlue_largeRegionDensity (phasePoint φ)⟩

end

end KiwiLean.S0605
