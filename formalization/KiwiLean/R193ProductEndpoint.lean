import KiwiLean.R193ModerateLattice
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete slicing: the total-minima endpoint from the unit-cell cover

We prove the endpoint of (2) by the dyadic counting estimate and a floor
cover, not by assuming the sharper intermediate Minkowski second theorem.
The reverse-volume product is the remaining external geometric input.
-/

open MeasureTheory
open scoped BigOperators ENNReal Pointwise Classical

namespace KiwiLean.R193ProductEndpoint

open R193UpperCollision (Grid Space realGrid evaluation closedPolar LatticeSpanned)
open R193Minima (convex_closedPolar symmetric_closedPolar exists_inner_coordinate_points
  polarLatticePoints mem_polarLatticePoints_iff card_polarLatticePoints_eq_ncard)

variable {n : ℕ}

def coordinateUnitCell (n : ℕ) : Set (Space n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1)

private theorem volume_coordinateUnitCell : volume (coordinateUnitCell n) = 1 := by
  rw [coordinateUnitCell, ← ZSpan.fundamentalDomain_pi_basisFun]
  exact R193PolarSample.volume_coordinate_fundamentalDomain n

private noncomputable def floorCoordinates (x : Space n) : Grid n := fun i => ⌊x i⌋

private theorem floor_remainder_mem_coordinateUnitCell (x : Space n) :
    x - realGrid (floorCoordinates x) ∈ coordinateUnitCell n := by
  intro i _
  change 0 ≤ x i - (⌊x i⌋ : ℝ) ∧ x i - (⌊x i⌋ : ℝ) < 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (x i)]⟩

/-- A coordinate bound on the primal body puts the actual unit cell inside
any sufficiently large polar dilate. -/
private theorem coordinateUnitCell_subset_polar_dilate (K : Set (Space n)) {M r : ℝ}
    (hr : 0 < r) (hMr : (n : ℝ) * M ≤ r)
    (hK : ∀ x ∈ K, ∀ i, |x i| ≤ M) : coordinateUnitCell n ⊆ r • closedPolar K := by
  intro f hf
  refine Set.mem_smul_set.mpr ⟨r⁻¹ • f, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
  intro x hx
  have heval : evaluation x f ≤ (n : ℝ) * M := by
    change (∑ i, f i * x i) ≤ (n : ℝ) * M
    calc
      _ ≤ ∑ _ : Fin n, M := by
        apply Finset.sum_le_sum
        intro i _
        have hi : f i ∈ Set.Ico (0 : ℝ) 1 := hf i (Set.mem_univ i)
        calc
          f i * x i ≤ f i * |x i| := mul_le_mul_of_nonneg_left (le_abs_self _) hi.1
          _ ≤ 1 * M := mul_le_mul hi.2.le (hK x hx i) (abs_nonneg _) (by norm_num)
          _ = M := one_mul _
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  change evaluation x (r⁻¹ • f) ≤ 1
  rw [map_smul, smul_eq_mul]
  calc
    _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (heval.trans hMr) (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'

private theorem sub_mem_dilate_of_convex_sym {C : Set (Space n)}
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℝ)
    {x y : Space n} (hx : x ∈ (c * t) • C) (hy : y ∈ ((1 - c) * t) • C) :
    x - y ∈ t • C := by
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hy
  let w := c • u + (1 - c) • (-v)
  have hw : w ∈ C := hC hu (hSym v hv) hc0 (sub_nonneg.mpr hc1) (by ring)
  refine Set.mem_smul_set.mpr ⟨w, hw, ?_⟩
  funext i
  simp only [w, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- Floor each point in the shrunken polar. The floor stays in the full
polar dilate if the remainder cell fits inside the allowed margin.
The shifted unit-volume cells then cover the shrunken polar. -/
theorem volume_shrunken_polar_le_lattice_count (K : Set (Space n))
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 < t)
    (hCell : coordinateUnitCell n ⊆ ((1 - c) * t) • closedPolar K) :
    volume ((c * t) • closedPolar K) ≤
      (((t • closedPolar K) ∩ Set.range (@realGrid n)).ncard : ℝ≥0∞) := by
  obtain ⟨eps, heps, hInner⟩ := exists_inner_coordinate_points hOrigin
  let S := polarLatticePoints K (⊤ : Submodule ℝ (Space n)) t eps
  have hCard : S.card = ((t • closedPolar K) ∩ Set.range (@realGrid n)).ncard := by
    simpa [S] using card_polarLatticePoints_eq_ncard K hSym (⊤ : Submodule ℝ (Space n))
      ht heps hInner
  have hCover : (c * t) • closedPolar K ⊆ ⋃ z ∈ S, realGrid z +ᵥ coordinateUnitCell n := by
    intro x hx
    let z := floorCoordinates x
    have hy : x - realGrid z ∈ coordinateUnitCell n := floor_remainder_mem_coordinateUnitCell x
    have hzPolar : realGrid z ∈ t • closedPolar K := by
      have hz := sub_mem_dilate_of_convex_sym (convex_closedPolar K) (symmetric_closedPolar hSym)
        hc0 hc1 t hx (hCell hy)
      rwa [sub_sub_cancel] at hz
    have hz : z ∈ S := (mem_polarLatticePoints_iff K hSym ⊤ ht heps hInner z).mpr
      ⟨Submodule.mem_top, hzPolar⟩
    refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, ?_⟩⟩
    exact Set.mem_vadd_set.mpr ⟨x - realGrid z, hy, by rw [vadd_eq_add]; abel⟩
  calc
    _ ≤ volume (⋃ z ∈ S, realGrid z +ᵥ coordinateUnitCell n) := measure_mono hCover
    _ ≤ ∑ z ∈ S, volume (realGrid z +ᵥ coordinateUnitCell n) :=
      measure_biUnion_finset_le (μ := volume) S _
    _ = (S.card : ℝ≥0∞) := by simp [volume_coordinateUnitCell]
    _ = _ := by rw [hCard]

/-- Pair the factors i+1 and n-i in n!. Their product is bounded by the
square of their common arithmetic mean (n+1)/2. -/
theorem factorial_le_midpoint_power (n : ℕ) :
    (n.factorial : ℝ) ≤ (((n : ℝ) + 1) / 2)^n := by
  let f (i : ℕ) : ℝ := (i : ℝ) + 1
  let g (i : ℕ) : ℝ := (n : ℝ) - i
  have hf : (∏ i ∈ Finset.range n, f i) = (n.factorial : ℝ) := by
    dsimp [f]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  have hg : (∏ i ∈ Finset.range n, g i) = (n.factorial : ℝ) := calc
    _ = ∏ i ∈ Finset.range n, f (n - 1 - i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      have he : n - 1 - i + 1 = n - i := by omega
      have hc : ((n - 1 - i : ℕ) : ℝ) + 1 = ((n - i : ℕ) : ℝ) := by exact_mod_cast he
      rw [Nat.cast_sub hlt.le] at hc
      exact hc.symm
    _ = _ := (Finset.prod_range_reflect f n).trans hf
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (n.factorial : ℝ)^2 = ∏ i ∈ Finset.range n, f i * g i := by
      rw [Finset.prod_mul_distrib, hf, hg, pow_two]
    _ ≤ ∏ _ ∈ Finset.range n, (((n : ℝ) + 1) / 2)^2 := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have hlt := Finset.mem_range.mp hi
        exact mul_nonneg (by dsimp [f]; positivity) (sub_nonneg.mpr (by exact_mod_cast hlt.le))
      · intro i _
        dsimp [f, g]
        nlinarith [sq_nonneg ((i : ℝ) + 1 - ((n : ℝ) - i))]
    _ = _ := by simp only [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm 2 n]

theorem four_pow_mul_factorial_le (n : ℕ) (hn : 2 ≤ n) :
    (4 : ℝ)^n * (n.factorial : ℝ) ≤ (3 : ℝ)^n * (n : ℝ)^n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (4 : ℝ)^n * (((n : ℝ) + 1) / 2)^n :=
      mul_le_mul_of_nonneg_left (factorial_le_midpoint_power n) (by positivity)
    _ = (4 * (((n : ℝ) + 1) / 2))^n := (mul_pow _ _ _).symm
    _ ≤ (3 * (n : ℝ))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := mul_pow _ _ _

open R193Minima (initialMinimaProduct successiveMinimum polar_successiveMinimum_one_le
  ncard_polar_lattice_section_le_successiveMinima exists_outer_coordinate_bound
  SpansWithLatticePoints)

/-- The elementary substitute for the sharp Minkowski-II intermediate bound.
At an explicitly large scale, combine the floor-cover lower count with the
dyadic upper count. The shrink can be chosen arbitrarily in (0,1). -/
theorem polar_minima_packing_bound (K : Set (Space n)) (hK : IsCompact K)
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hSpan : SpansWithLatticePoints K) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    volume (closedPolar K) ≠ ∞ ∧
      c^n * (volume (closedPolar K)).toReal * initialMinimaProduct (closedPolar K) n ≤ (4 : ℝ)^n := by
  obtain ⟨M, hM, hOuter⟩ := exists_outer_coordinate_bound hK
  let C := closedPolar K
  let a (i : ℕ) := successiveMinimum C i
  let s : ℝ := ∑ i : Fin n, a i
  let t : ℝ := 1 + s + (n : ℝ) * M / (1 - c)
  have ha (i : Fin n) : 0 < a i :=
    zero_lt_one.trans_le (polar_successiveMinimum_one_le hSym hK hSpan i.isLt)
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => (ha i).le)
  have hmargin : 0 < 1 - c := sub_pos.mpr hc1
  have hterm : 0 ≤ (n : ℝ) * M / (1 - c) := by positivity
  have ht : 0 < t := by dsimp [t]; linarith
  have hMbound : (n : ℝ) * M ≤ (1 - c) * t := by
    have h : (n : ℝ) * M / (1 - c) ≤ t := by dsimp [t]; linarith
    simpa only [mul_comm] using (div_le_iff₀ hmargin).1 h
  have hCell := coordinateUnitCell_subset_polar_dilate K (mul_pos hmargin ht) hMbound hOuter
  let N := ((t • C) ∩ Set.range (@realGrid n)).ncard
  have hFloor : volume ((c * t) • C) ≤ (N : ℝ≥0∞) :=
    volume_shrunken_polar_le_lattice_count K hOrigin hSym hc.le hc1.le ht hCell
  have hScale : volume ((c * t) • C) = ENNReal.ofReal ((c * t)^n) * volume C := by
    simpa only [Module.finrank_fin_fun] using
      Measure.addHaar_smul_of_nonneg (volume : Measure (Space n))
        (mul_nonneg hc.le ht.le) C
  rw [hScale] at hFloor
  have hCfinite : volume C ≠ ∞ := by
    intro hTop
    have hPos : ENNReal.ofReal ((c * t)^n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos hc ht) _)).ne'
    rw [hTop, ENNReal.mul_top hPos] at hFloor
    exact ENNReal.natCast_ne_top N (top_unique hFloor)
  have hFloorReal : (c * t)^n * (volume C).toReal ≤ (N : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) hFloor
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (c * t)^n),
      ENNReal.toReal_natCast] using h
  have hLarge (i : Fin n) : a i ≤ 4 * t := by
    have hiS : a i ≤ s := Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ i)
    have hst : s ≤ t := by dsimp [t]; linarith
    exact (hiS.trans hst).trans (by linarith)
  have hDyadic : (N : ℝ) ≤ ∏ i : Fin n, max 1 (4 * t / a i) := by
    have h := ncard_polar_lattice_section_le_successiveMinima K hK hOrigin hSym hSpan
      (⊤ : Submodule ℝ (Space n)) (R := t / 2) (by positivity)
    have h2 : 2 * (t / 2) = t := by ring
    have h8 : 8 * (t / 2) = 4 * t := by ring
    have hRank : Module.finrank ℝ (⊤ : Submodule ℝ (Space n)) = n := by
      rw [finrank_top, Module.finrank_fin_fun]
    have h' : (N : ℝ) ≤
        ∏ i : Fin (Module.finrank ℝ (⊤ : Submodule ℝ (Space n))), max 1 (4 * t / a i) := by
      simpa [N, C, a, h2, h8] using h
    exact h'.trans_eq (congrArg (fun k : ℕ => ∏ i : Fin k, max 1 (4 * t / a i)) hRank)
  let P := initialMinimaProduct C n
  have hP : 0 < P := Finset.prod_pos (fun i hi =>
    zero_lt_one.trans_le (polar_successiveMinimum_one_le hSym hK hSpan (Finset.mem_range.mp hi)))
  have hProduct : (∏ i : Fin n, max 1 (4 * t / a i)) = (4 * t)^n / P := calc
    _ = ∏ i : Fin n, 4 * t / a i := by
      apply Finset.prod_congr rfl
      intro i _
      exact max_eq_right ((le_div_iff₀ (ha i)).mpr (by simpa only [one_mul] using hLarge i))
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fin.prod_univ_eq_prod_range a n]
      rfl
  have hMain : (c * t)^n * (volume C).toReal * P ≤ (4 * t)^n :=
    (le_div_iff₀ hP).1 (hFloorReal.trans (hDyadic.trans_eq hProduct))
  refine ⟨hCfinite, le_of_mul_le_mul_right ?_ (pow_pos ht n)⟩
  calc
    c^n * (volume C).toReal * P * t^n = (c * t)^n * (volume C).toReal * P := by
      rw [mul_pow]
      ring
    _ ≤ _ := hMain
    _ = _ := mul_pow _ _ _

open R193ModerateLattice (moderate_volume_lattice_slice_of_total_product_and_polar_volume)

/-- At covolume one, the scale used in the source is n times the nth root
of the actual volume. -/
noncomputable def standardVolumeScale (K : Set (Space n)) : ℝ :=
  (n : ℝ) * (volume K).toReal ^ (1 / (n : ℝ))

theorem standardVolumeScale_pow (K : Set (Space n)) (hn : 0 < n) :
    standardVolumeScale K ^ n = (n : ℝ)^n * (volume K).toReal := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : ((volume K).toReal ^ (1 / (n : ℝ)))^n = (volume K).toReal := by
    rw [← Real.rpow_mul_natCast ENNReal.toReal_nonneg, one_div, inv_mul_cancel₀ hn', Real.rpow_one]
  rw [standardVolumeScale, mul_pow, h]

private theorem volume_toReal_pos_of_origin (K : Set (Space n)) (hK : IsCompact K)
    (hOrigin : (0 : Space n) ∈ interior K) : 0 < (volume K).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0, hOrigin⟩).ne' hK.measure_ne_top

theorem standardVolumeScale_pos (K : Set (Space n)) (hn : 0 < n) (hK : IsCompact K)
    (hOrigin : (0 : Space n) ∈ interior K) : 0 < standardVolumeScale K :=
  mul_pos (by exact_mod_cast hn)
    (Real.rpow_pos_of_pos (volume_toReal_pos_of_origin K hK hOrigin) _)

/-- The external reverse-volume inequality used in the source, with the
actual ambient Lebesgue measure on both the primal body and its polar. -/
def ReverseVolumeProductBound (K : Set (Space n)) : Prop :=
  ENNReal.ofReal (Real.pi^n / (n.factorial : ℝ)) ≤ volume K * volume (closedPolar K)

/-- The final inequality of (2) and the polar volume input for the sample
both follow from the external reverse-volume inequality. The sharp
Minkowski II intermediate inequality is not used or claimed. -/
theorem polar_estimates_of_reverse_volume_product (K : Set (Space n))
    (hn : 2 ≤ n) (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (hReverse : ReverseVolumeProductBound K) :
    initialMinimaProduct (closedPolar K) n ≤ standardVolumeScale K ^ n ∧
    ENNReal.ofReal ((2 / standardVolumeScale K)^n) ≤ volume (closedPolar K) := by
  let C := closedPolar K
  let U : ℝ := (volume C).toReal
  let V : ℝ := (volume K).toReal
  let P : ℝ := initialMinimaProduct C n
  let T : ℝ := standardVolumeScale K
  let c : ℝ := 3 / Real.pi
  have hp : 0 < c := div_pos (by norm_num) Real.pi_pos
  have hc : c < 1 := (div_lt_one₀ Real.pi_pos).mpr Real.pi_gt_three
  have hcp : c * Real.pi = 3 := div_mul_cancel₀ _ Real.pi_ne_zero
  have hV : 0 < V := volume_toReal_pos_of_origin K hK hOrigin
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i hi =>
    zero_le_one.trans (polar_successiveMinimum_one_le hSym hK hSpan (Finset.mem_range.mp hi)))
  have hFact : 0 < (n.factorial : ℝ) := by positivity
  have hn0 : 0 < n := by omega
  have hT : 0 < T := standardVolumeScale_pos K hn0 hK hOrigin
  have hTpow : T^n = (n : ℝ)^n * V := standardVolumeScale_pow K hn0
  obtain ⟨hCfinite, hPack⟩ := polar_minima_packing_bound K hK hOrigin hSym hSpan hp hc
  have hRevReal : Real.pi^n / (n.factorial : ℝ) ≤ V * U := by
    have hProdFinite : volume K * volume C ≠ ∞ :=
      (ENNReal.mul_lt_top hK.measure_lt_top (lt_top_iff_ne_top.mpr hCfinite)).ne
    have h := ENNReal.toReal_mono hProdFinite hReverse
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^n / (n.factorial : ℝ)),
      ENNReal.toReal_mul] using h
  have hScaledRev : (3 : ℝ)^n / (n.factorial : ℝ) ≤ c^n * U * V := calc
    _ = c^n * (Real.pi^n / (n.factorial : ℝ)) := by rw [← mul_div_assoc, ← mul_pow, hcp]
    _ ≤ c^n * (V * U) := mul_le_mul_of_nonneg_left hRevReal (by positivity)
    _ = _ := by ring
  have hMul : ((3 : ℝ)^n / (n.factorial : ℝ)) * P ≤ (4 : ℝ)^n * V := calc
    _ ≤ (c^n * U * V) * P := mul_le_mul_of_nonneg_right hScaledRev hP
    _ = (c^n * U * P) * V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPack hV.le
  have hCompare : (4 : ℝ)^n ≤ ((3 : ℝ)^n / (n.factorial : ℝ)) * (n : ℝ)^n := by
    calc
      _ ≤ ((3 : ℝ)^n * (n : ℝ)^n) / (n.factorial : ℝ) :=
        (le_div_iff₀ hFact).mpr (four_pow_mul_factorial_le n hn)
      _ = _ := by ring
  have hAll : P ≤ T^n := by
    rw [hTpow]
    apply le_of_mul_le_mul_left ?_ (by positivity : 0 < (3 : ℝ)^n / (n.factorial : ℝ))
    calc
      _ ≤ (4 : ℝ)^n * V := hMul
      _ ≤ (((3 : ℝ)^n / (n.factorial : ℝ)) * (n : ℝ)^n) * V :=
        mul_le_mul_of_nonneg_right hCompare hV.le
      _ = _ := mul_assoc _ _ _
  have hFactLe : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hVolLower : (2 / T)^n ≤ U := calc
    _ = (2 : ℝ)^n / ((n : ℝ)^n * V) := by rw [div_pow, hTpow]
    _ ≤ Real.pi^n / ((n : ℝ)^n * V) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) _)
        (by positivity)
    _ ≤ Real.pi^n / ((n.factorial : ℝ) * V) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hFactLe hV.le)
    _ = (Real.pi^n / (n.factorial : ℝ)) / V := by rw [div_div]
    _ ≤ U := (div_le_iff₀ hV).mpr (by simpa only [mul_comm U V] using hRevReal)
  refine ⟨hAll, ?_⟩
  exact (ENNReal.ofReal_le_ofReal hVolLower).trans_eq (ENNReal.ofReal_toReal hCfinite)

/-- The moderate-volume hard-case lattice slice with the actual normalized
scale, taking only the external reverse-volume black box. The hard product
and moderate-volume inequalities here are the case conditions. -/
theorem moderate_volume_lattice_slice_of_reverse_volume_product (K : Set (Space n))
    (hn : 2 ≤ n) (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (hvol : standardVolumeScale K ≤ (16 : ℝ)^n)
    (j : ℕ) (hj : 2 * j < n)
    (hHard : (1 / 2 : ℝ)^n * standardVolumeScale K ^ j <
      initialMinimaProduct (closedPolar K) j)
    (hReverse : ReverseVolumeProductBound K) :
    ∃ H : Submodule ℝ (Space n), LatticeSpanned H ∧ Module.finrank ℝ H = n - j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * standardVolumeScale K))^j *
        ((K ∩ (H : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨hAll, hPolar⟩ := polar_estimates_of_reverse_volume_product
    K hn hK hOrigin hSym hSpan hReverse
  exact moderate_volume_lattice_slice_of_total_product_and_polar_volume K hK hOrigin hSym hSpan
    (standardVolumeScale_pos K (by omega) hK hOrigin) hvol j hj hAll hHard hPolar

end KiwiLean.R193ProductEndpoint
