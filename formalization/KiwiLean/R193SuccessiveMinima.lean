import KiwiLean.R193DyadicRefinement
import KiwiLean.R193UpperCollision
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Discrete slicing: actual successive minima and the low-rank section count

Successive minima are infima of radii realizing an ambient lattice-span rank.
On a real subspace, a short lattice span is contained in the ambient one,
and its dimension gives the exact threshold count for the dyadic bound.
-/

open scoped BigOperators Pointwise Classical

namespace KiwiLean.R193Minima

open R193Dyadic (Grid Space realify shortSpan short_lattice_count_le_minima_product)
open R193UpperCollision (ShortNormal closedPolar evaluation dotBilin dotBilin_nondegenerate
  evaluation_realGrid intDot realGrid realGrid_injective shortNormal_iff_mem_scaled_polar)

variable {n : ℕ}

/-- Positive dilations in which the actual standard-lattice vectors span
at least `i+1` dimensions. Indices of minima are zero-based. -/
def rankRadii (C : Set (Space n)) (i : ℕ) : Set ℝ :=
  {ρ | 0 < ρ ∧ i + 1 ≤ Module.finrank ℝ (shortSpan C ⊤ ρ)}

/-- The usual successive minimum, expressed by the span-rank criterion. -/
noncomputable def successiveMinimum (C : Set (Space n)) (i : ℕ) : ℝ :=
  sInf (rankRadii C i)

theorem rankRadii_bddBelow (C : Set (Space n)) (i : ℕ) : BddBelow (rankRadii C i) :=
  ⟨0, fun _ h => h.1.le⟩

theorem successiveMinimum_le_of_rank (C : Set (Space n)) (i : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : i + 1 ≤ Module.finrank ℝ (shortSpan C ⊤ ρ)) :
    successiveMinimum C i ≤ ρ :=
  csInf_le (rankRadii_bddBelow C i) ⟨hρ, hr⟩

theorem successiveMinimum_le_successiveMinimum (C : Set (Space n))
    {i j : ℕ} (hij : i ≤ j) (h : (rankRadii C j).Nonempty) :
    successiveMinimum C i ≤ successiveMinimum C j := by
  apply le_csInf h
  intro ρ hρ
  exact successiveMinimum_le_of_rank C i hρ.1 ((Nat.succ_le_succ hij).trans hρ.2)

private theorem shortSpan_le_subspace (C : Set (Space n)) (W : Submodule ℝ (Space n))
    (ρ : ℝ) : shortSpan C W ρ ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  exact hu.1

private theorem shortSpan_mono_subspace (C : Set (Space n)) (ρ : ℝ)
    {W V : Submodule ℝ (Space n)} (h : W ≤ V) :
    shortSpan C W ρ ≤ shortSpan C V ρ := by
  apply Submodule.span_mono
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, ⟨h hu.1, hu.2⟩, rfl⟩

/-- If the short span in `W` has dimension `s`, the ambient short span has
dimension at least `s`. Thus each of the first `s` genuine successive
minima is at most `ρ`. No attainment of an infimum is used here. -/
theorem shortSpan_rank_le_minima_profile (C : Set (Space n))
    (W : Submodule ℝ (Space n)) {ρ : ℝ} (hρ : 0 < ρ) :
    Module.finrank ℝ (shortSpan C W ρ) ≤
      ((Finset.univ : Finset (Fin (Module.finrank ℝ W))).filter
        (fun i : Fin (Module.finrank ℝ W) => successiveMinimum C (i : ℕ) ≤ ρ)).card := by
  let s := Module.finrank ℝ (shortSpan C W ρ)
  let r := Module.finrank ℝ W
  have hsr : s ≤ r := Submodule.finrank_mono (shortSpan_le_subspace C W ρ)
  have hambient : s ≤ Module.finrank ℝ (shortSpan C ⊤ ρ) :=
    Submodule.finrank_mono (shortSpan_mono_subspace C ρ le_top)
  let f (i : Fin s) : Fin r := Fin.castLE hsr i
  let F : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => successiveMinimum C (i : ℕ) ≤ ρ)
  have hmap : Set.MapsTo f (↑(Finset.univ : Finset (Fin s))) (↑F) := by
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, successiveMinimum_le_of_rank C i hρ
      ((Nat.succ_le_of_lt i.isLt).trans hambient)⟩
  have hInj : Function.Injective f := by
    intro i j h
    have hh : (f i).val = (f j).val := congrArg (fun w : Fin r => w.val) h
    exact Fin.ext hh
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card_of_injOn f hmap hInj.injOn

/-- The dyadic count bound, now with the rank profile derived from genuine
successive minima rather than supplied as a hypothesis. -/
theorem short_lattice_count_le_successive_minima (C : Set (Space n))
    (hC : Convex ℝ C) (hSym : ∀ x ∈ C, -x ∈ C) {R : ℝ} (hR : 0 < R)
    (W : Submodule ℝ (Space n)) (P : Finset (Grid n))
    (hP : ∀ x ∈ P, realify x ∈ W ∧ realify x ∈ (2 * R) • C)
    (hpos : ∀ i : Fin (Module.finrank ℝ W), 0 < successiveMinimum C i) :
    (P.card : ℝ) ≤ ∏ i : Fin (Module.finrank ℝ W), max 1 (8 * R / successiveMinimum C i) := by
  exact short_lattice_count_le_minima_product C hC hSym R W P hP
    (fun i : Fin (Module.finrank ℝ W) => successiveMinimum C i) hpos (fun ℓ =>
      shortSpan_rank_le_minima_profile C W (by positivity : 0 < 4 * R / (2 : ℝ)^ℓ))

/-- The polar is convex because every one of its defining evaluations is
linear in the normal. -/
theorem convex_closedPolar (K : Set (Space n)) : Convex ℝ (closedPolar K) := by
  intro u hu v hv a b ha hb hab x hx
  change evaluation x (a • u + b • v) ≤ 1
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hu x hx) ha)
      (mul_le_mul_of_nonneg_left (hv x hx) hb)
    _ = 1 := by simpa only [mul_one] using hab

theorem symmetric_closedPolar {K : Set (Space n)} (hSym : ∀ x ∈ K, -x ∈ K) :
    ∀ u ∈ closedPolar K, -u ∈ closedPolar K := by
  intro u hu x hx
  have hh := hu (-x) (hSym x hx)
  change dotBilin (-x) u ≤ 1 at hh
  rw [map_neg, LinearMap.neg_apply] at hh
  change evaluation x (-u) ≤ 1
  rw [map_neg]
  exact hh

private theorem evaluation_swap (u x : Space n) : evaluation u x = evaluation x u := by
  change (∑ i, x i * u i) = ∑ i, u i * x i
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem evaluation_coordinate (x : Space n) (i : Fin n) (c : ℝ) :
    evaluation x (Pi.single (M := fun _ : Fin n => ℝ) i c) = c * x i := by
  change (∑ j, Pi.single (M := fun _ : Fin n => ℝ) i c j * x j) = c * x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

private theorem realify_int_single (i : Fin n) :
    realify (Pi.single (M := fun _ : Fin n => ℤ) i 1) =
      Pi.single (M := fun _ : Fin n => ℝ) i 1 := by
  funext j
  change (((Pi.single (M := fun _ : Fin n => ℤ) i 1) j : ℤ) : ℝ) =
    (Pi.single (M := fun _ : Fin n => ℝ) i 1) j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- Compactness supplies a strictly positive uniform coordinate bound. -/
theorem exists_outer_coordinate_bound {K : Set (Space n)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ i, |x i| ≤ M := by
  obtain ⟨M, hM, hball⟩ := hK.isBounded.subset_ball_lt (0 : ℝ) (0 : Space n)
  refine ⟨M, hM, ?_⟩
  intro x hx i
  have hnorm : ‖x‖ < M := by
    simpa only [Metric.mem_ball, dist_zero_right] using hball hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans hnorm.le

/-- An interior origin supplies a positive segment along every coordinate
axis. These give an explicit bounding box for short normals. -/
theorem exists_inner_coordinate_points {K : Set (Space n)}
    (hK : (0 : Space n) ∈ interior K) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i eps ∈ K := by
  obtain ⟨eps, heps, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  refine ⟨eps / 2, by linarith, ?_⟩
  intro i
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < eps / 2)]
  linarith

/-- The individual standard coordinate normals already span the ambient
space at any positive uniform coordinate bound on the body. -/
theorem shortSpan_polar_top_of_coordinate_bound (K : Set (Space n))
    (hSym : ∀ x ∈ K, -x ∈ K) {M : ℝ} (hM : 0 < M)
    (hK : ∀ x ∈ K, ∀ i, |x i| ≤ M) :
    shortSpan (closedPolar K) ⊤ M = ⊤ := by
  apply top_unique
  calc
    (⊤ : Submodule ℝ (Space n)) = Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin n))) :=
      (Pi.basisFun ℝ (Fin n)).span_eq.symm
    _ ≤ shortSpan (closedPolar K) ⊤ M := ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let u : Grid n := Pi.single i 1
  have hu : realGrid u = Pi.single (M := fun _ : Fin n => ℝ) i 1 :=
    realify_int_single i
  have hShort : ShortNormal K M u := by
    intro x hx
    rw [hu, evaluation_coordinate, one_mul]
    exact hK x hx i
  have hp : realify u ∈ M • closedPolar K :=
    (shortNormal_iff_mem_scaled_polar hSym hM u).mp hShort
  exact Submodule.subset_span ⟨u, ⟨Submodule.mem_top, hp⟩,
    hu.trans (Pi.basisFun_apply ℝ (Fin n) i).symm⟩

/-- In a compact body the first `n` polar rank radii sets are not empty. -/
theorem rankRadii_polar_nonempty {K : Set (Space n)} (hSym : ∀ x ∈ K, -x ∈ K)
    (hK : IsCompact K) {i : ℕ} (hi : i < n) :
    (rankRadii (closedPolar K) i).Nonempty := by
  obtain ⟨M, hM, hBound⟩ := exists_outer_coordinate_bound hK
  refine ⟨M, hM, ?_⟩
  rw [shortSpan_polar_top_of_coordinate_bound K hSym hM hBound, finrank_top,
    Module.finrank_fin_fun]
  exact Nat.succ_le_of_lt hi

/-- The original hypothesis that the body's actual lattice points span
the full real ambient space. -/
def SpansWithLatticePoints (K : Set (Space n)) : Prop :=
  Submodule.span ℝ (realify '' {z : Grid n | realify z ∈ K}) = ⊤

private theorem shortNormal_eq_zero_of_spanning {K : Set (Space n)}
    (hSpan : SpansWithLatticePoints K) {R : ℝ} (hR : R < 1)
    {u : Grid n} (hu : ShortNormal K R u) : realify u = 0 := by
  let f : Space n →ₗ[ℝ] ℝ := dotBilin (realGrid u)
  have hker : Submodule.span ℝ (realify '' {z : Grid n | realify z ∈ K}) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hAbs : |(intDot u x : ℝ)| < 1 := by
      exact (by simpa only [evaluation_realGrid] using hu (realGrid x) hx : |(intDot u x : ℝ)| ≤ R).trans_lt hR
    have hAbsInt : |intDot u x| < (1 : ℤ) := by exact_mod_cast hAbs
    have hZero : intDot u x = 0 := Int.eq_zero_of_abs_lt_dvd (one_dvd _) hAbsInt
    change realify x ∈ f.ker
    rw [LinearMap.mem_ker]
    change evaluation (realGrid u) (realGrid x) = 0
    rw [evaluation_swap, evaluation_realGrid, hZero, Int.cast_zero]
  have hTop : (⊤ : Submodule ℝ (Space n)) ≤ f.ker := hSpan ▸ hker
  apply dotBilin_nondegenerate.1
  intro x
  exact hTop Submodule.mem_top

/-- A radius below one contributes no nonzero lattice normal to the ambient
short span when the original body's lattice points span. -/
theorem shortSpan_polar_bot_of_lt_one {K : Set (Space n)}
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    shortSpan (closedPolar K) (⊤ : Submodule ℝ (Space n)) ρ = ⊥ := by
  refine le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  rw [shortNormal_eq_zero_of_spanning hSpan hr
    ((shortNormal_iff_mem_scaled_polar hSym hρ u).mpr hu.2)]
  exact Submodule.zero_mem _

/-- Every ambient polar minimum in the original range is at least one.
Here the positivity is proved from integral evaluation, not assumed. -/
theorem polar_successiveMinimum_one_le {K : Set (Space n)} (hSym : ∀ x ∈ K, -x ∈ K)
    (hK : IsCompact K) (hSpan : SpansWithLatticePoints K) {i : ℕ} (hi : i < n) :
    1 ≤ successiveMinimum (closedPolar K) i := by
  apply le_csInf (rankRadii_polar_nonempty hSym hK hi)
  intro ρ hρ
  by_contra! hsmall
  have hRank := hρ.2
  rw [shortSpan_polar_bot_of_lt_one hSym hSpan hρ.1 hsmall, finrank_bot] at hRank
  omega

/-- Finite enumeration of all integer vectors in the coordinate interval. -/
noncomputable def integerBox (n : ℕ) (b : ℤ) : Finset (Grid n) :=
  Finset.univ.image (fun (u : Fin n → ↥(Finset.Icc (-b) b)) i => (u i : ℤ))

theorem mem_integerBox {b : ℤ} {u : Grid n} :
    u ∈ integerBox n b ↔ ∀ i, |u i| ≤ b := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    intro i
    exact abs_le.mpr (Finset.mem_Icc.mp (v i).property)
  · intro h
    exact Finset.mem_image.mpr
      ⟨fun i => ⟨u i, Finset.mem_Icc.mpr (abs_le.mp (h i))⟩, Finset.mem_univ _, rfl⟩

/-- Finite enumeration of short lattice normals in a subspace, using a
coordinate segment size `eps` in the original body. -/
noncomputable def polarLatticePoints (K : Set (Space n)) (W : Submodule ℝ (Space n))
    (radius eps : ℝ) : Finset (Grid n) :=
  (integerBox n ⌈radius / eps⌉).filter fun z => realGrid z ∈ W ∧ ShortNormal K radius z

theorem mem_polarLatticePoints_iff_shortNormal (K : Set (Space n))
    (W : Submodule ℝ (Space n)) (radius : ℝ) {eps : ℝ} (heps : 0 < eps)
    (hInner : ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i eps ∈ K) (z : Grid n) :
    z ∈ polarLatticePoints K W radius eps ↔ realGrid z ∈ W ∧ ShortNormal K radius z := by
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    refine Finset.mem_filter.mpr ⟨mem_integerBox.mpr ?_, hz⟩
    intro i
    have h := hz.2 _ (hInner i)
    rw [evaluation_swap, evaluation_coordinate, abs_mul, abs_of_pos heps] at h
    have hdiv : |(z i : ℝ)| ≤ radius / eps :=
      (le_div_iff₀ heps).2 (by simpa only [realGrid, mul_comm] using h)
    exact_mod_cast hdiv.trans (Int.le_ceil (radius / eps))

theorem mem_polarLatticePoints_iff (K : Set (Space n)) (hSym : ∀ x ∈ K, -x ∈ K)
    (W : Submodule ℝ (Space n)) {radius eps : ℝ} (hradius : 0 < radius) (heps : 0 < eps)
    (hInner : ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i eps ∈ K) (z : Grid n) :
    z ∈ polarLatticePoints K W radius eps ↔ realGrid z ∈ W ∧ realGrid z ∈ radius • closedPolar K := by
  rw [mem_polarLatticePoints_iff_shortNormal K W radius heps hInner,
    shortNormal_iff_mem_scaled_polar hSym hradius]

/-- The box implementation counts exactly the real polar dilate intersected
with the real subspace and the standard integer lattice. -/
theorem card_polarLatticePoints_eq_ncard (K : Set (Space n)) (hSym : ∀ x ∈ K, -x ∈ K)
    (W : Submodule ℝ (Space n)) {radius eps : ℝ} (hradius : 0 < radius) (heps : 0 < eps)
    (hInner : ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i eps ∈ K) :
    (polarLatticePoints K W radius eps).card =
      ((radius • closedPolar K) ∩ (W : Set (Space n)) ∩ Set.range (@realGrid n)).ncard := by
  have hset : realGrid '' (polarLatticePoints K W radius eps : Set (Grid n)) =
      (radius • closedPolar K) ∩ (W : Set (Space n)) ∩ Set.range (@realGrid n) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_inter_iff, Set.mem_range,
      mem_polarLatticePoints_iff K hSym W hradius heps hInner]
    constructor
    · rintro ⟨z, ⟨hzW, hzC⟩, rfl⟩
      exact ⟨⟨hzC, hzW⟩, ⟨z, rfl⟩⟩
    · rintro ⟨⟨hxC, hxW⟩, z, rfl⟩
      exact ⟨z, ⟨hxW, hxC⟩, rfl⟩
  rw [← hset, Set.ncard_image_of_injective _ realGrid_injective, Set.ncard_coe_finset]

/-- The first inequality of (5) for an exhaustive finset of actual polar
lattice points, with genuine minima and no assumed rank profile. -/
theorem card_polarLatticePoints_le_successiveMinima (K : Set (Space n)) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (W : Submodule ℝ (Space n)) {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps)
    (hInner : ∀ i, Pi.single (M := fun _ : Fin n => ℝ) i eps ∈ K) :
    ((polarLatticePoints K W (2 * R) eps).card : ℝ) ≤
      ∏ i : Fin (Module.finrank ℝ W), max 1 (8 * R / successiveMinimum (closedPolar K) i) := by
  have hd : Module.finrank ℝ W ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le W
  exact short_lattice_count_le_successive_minima (closedPolar K) (convex_closedPolar K)
    (symmetric_closedPolar hSym) hR W (polarLatticePoints K W (2 * R) eps)
    (fun z hz => (mem_polarLatticePoints_iff K hSym W (by positivity) heps hInner z).mp hz)
    (fun i => lt_of_lt_of_le zero_lt_one (polar_successiveMinimum_one_le hSym hK hSpan (i.isLt.trans_le hd)))

/-- The first inequality of (5) as a count on the actual real set. -/
theorem ncard_polar_lattice_section_le_successiveMinima (K : Set (Space n))
    (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (W : Submodule ℝ (Space n)) {R : ℝ} (hR : 0 < R) :
    ((((2 * R) • closedPolar K) ∩ (W : Set (Space n)) ∩ Set.range (@realGrid n)).ncard : ℝ) ≤
      ∏ i : Fin (Module.finrank ℝ W), max 1 (8 * R / successiveMinimum (closedPolar K) i) := by
  obtain ⟨eps, heps, hInner⟩ := exists_inner_coordinate_points hOrigin
  rw [← card_polarLatticePoints_eq_ncard K hSym W (by positivity) heps hInner]
  exact card_polarLatticePoints_le_successiveMinima K hK hSym hSpan W hR heps hInner

/-- The initial products of the genuine successive minima. -/
noncomputable def initialMinimaProduct (C : Set (Space n)) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, successiveMinimum C i

private theorem eq_range_card_of_downward_closed (A : Finset ℕ)
    (hdown : ∀ i ∈ A, ∀ j ≤ i, j ∈ A) :
    A = Finset.range A.card := by
  by_cases hn : A.Nonempty
  · let m := A.max' hn
    have hm : m ∈ A := Finset.max'_mem A hn
    have heq : A = Finset.range (m+1) := by
      apply Finset.Subset.antisymm
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A i hi))
      · intro i hi
        exact hdown m hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hc : A.card = m+1 := by rw [heq, Finset.card_range]
    rw [hc]
    exact heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Cap the factors at one and use just the one short initial product from
(4). The indices with a nontrivial factor form an initial segment. -/
theorem capped_minima_product_le (a : ℕ → ℝ) (n r : ℕ) {D T : ℝ}
    (hD : 1 ≤ D) (hT : 0 < T) (hpos : ∀ i < r, 0 < a i)
    (hmono : ∀ i j, i ≤ j → j < r → a i ≤ a j)
    (hInit : ∀ s ≤ r, (1 / 4 : ℝ)^n * T^s ≤ ∏ i ∈ Finset.range s, a i) :
    (∏ i : Fin r, max 1 (8 * (D * T) / a i)) ≤ (4 : ℝ)^n * (8 * D)^r := by
  let Q : ℝ := 8 * (D * T)
  let A := (Finset.range r).filter (fun i => a i ≤ Q)
  let s := A.card
  have hs : s ≤ r := by
    simpa only [Finset.card_range] using
      Finset.card_le_card (Finset.filter_subset (fun i => a i ≤ Q) (Finset.range r))
  have hA : A = Finset.range s := by
    apply eq_range_card_of_downward_closed
    intro i hi j hji
    obtain ⟨hir, hiQ⟩ := Finset.mem_filter.mp hi
    have hiLT := Finset.mem_range.mp hir
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hji.trans_lt hiLT),
      (hmono j i hji hiLT).trans hiQ⟩
  have hProd : (∏ i : Fin r, max 1 (Q / a i)) = Q^s / ∏ i ∈ Finset.range s, a i := calc
    _ = ∏ i ∈ Finset.range r, max 1 (Q / a i) := Fin.prod_univ_eq_prod_range _ _
    _ = ∏ i ∈ Finset.range r, if a i ≤ Q then Q / a i else 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      have ha := hpos i (Finset.mem_range.mp hi)
      by_cases h : a i ≤ Q
      · rw [ite_eq_left h, max_eq_right ((le_div_iff₀ ha).2 (by simpa only [one_mul] using h))]
      · rw [ite_eq_right h, max_eq_left ((div_le_iff₀ ha).2
          (by simpa only [one_mul] using (lt_of_not_ge h).le))]
    _ = ∏ i ∈ A, Q / a i := (Finset.prod_filter (fun i => a i ≤ Q) (fun i => Q / a i)).symm
    _ = _ := by rw [hA, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hTpow : T^s ≠ 0 := pow_ne_zero s hT.ne'
  change (∏ i : Fin r, max 1 (Q / a i)) ≤ _
  rw [hProd]
  calc
    _ ≤ Q^s / ((1 / 4 : ℝ)^n * T^s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hInit s hs)
    _ = (4 : ℝ)^n * (8 * D)^s := by
      rw [show Q = (8 * D) * T by dsimp [Q]; ring, mul_pow, mul_div_mul_right _ _ hTpow,
        one_div_pow, one_div, div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ (8 : ℝ) * D) hs)
        (by positivity)

/-- The low-rank covering set for the collision argument. It contains
exactly the short standard-lattice normals in `W`, with the bound in (5).
Only the initial-product estimate (4) is supplied here; the rank profile,
positivity, actual enumeration and capped product have been proved. -/
theorem exists_polar_low_rank_cover (K : Set (Space n)) (hK : IsCompact K)
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hSpan : SpansWithLatticePoints K) (W : Submodule ℝ (Space n))
    {D T : ℝ} (hD : 1 ≤ D) (hT : 0 < T)
    (hInit : ∀ s ≤ Module.finrank ℝ W,
      (1 / 4 : ℝ)^n * T^s ≤ initialMinimaProduct (closedPolar K) s) :
    ∃ B : Finset (Grid n),
      (∀ z, z ∈ B ↔ realGrid z ∈ W ∧ ShortNormal K (2 * (D * T)) z) ∧
        (B.card : ℝ) ≤ (4 : ℝ)^n * (8 * D)^Module.finrank ℝ W := by
  obtain ⟨eps, heps, hInner⟩ := exists_inner_coordinate_points hOrigin
  have hd : Module.finrank ℝ W ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le W
  refine ⟨polarLatticePoints K W (2 * (D * T)) eps,
    mem_polarLatticePoints_iff_shortNormal K W (2 * (D * T)) heps hInner, ?_⟩
  have hDT : 0 < D * T := mul_pos (zero_lt_one.trans_le hD) hT
  exact (card_polarLatticePoints_le_successiveMinima K hK hSym hSpan W hDT heps hInner).trans
    (capped_minima_product_le (successiveMinimum (closedPolar K)) n (Module.finrank ℝ W)
      hD hT
      (fun i hi => zero_lt_one.trans_le (polar_successiveMinimum_one_le hSym hK hSpan (hi.trans_le hd)))
      (fun i j hij hj => successiveMinimum_le_successiveMinimum (closedPolar K) hij
        (rankRadii_polar_nonempty hSym hK (hj.trans_le hd))) hInit)

/-- The arithmetic implication (2) and the hard product branch give (4).
We compare the middle and tail averages of the logarithms of `a i / T`;
there is no exponentiation by a real level-dependent power. -/
theorem short_initial_products_of_total_and_hard_case (a : ℕ → ℝ)
    {n j : ℕ} (hj : 2 * j < n) {T : ℝ} (hT : 0 < T)
    (ha : ∀ i < n, 0 < a i)
    (hmono : ∀ i k, i ≤ k → k < n → a i ≤ a k)
    (hAll : (∏ i ∈ Finset.range n, a i) ≤ T^n)
    (hHard : (1 / 2 : ℝ)^n * T^j < ∏ i ∈ Finset.range j, a i) :
    ∀ s ≤ j, (1 / 4 : ℝ)^n * T^s ≤ ∏ i ∈ Finset.range s, a i := by
  intro s hsj
  have hjn : j < n := by omega
  have hsn : s ≤ n := hsj.trans hjn.le
  let q (k : ℕ) := (∏ i ∈ Finset.range k, a i) / T^k
  let b (i : ℕ) := Real.log (a i / T)
  let p (k : ℕ) := ∑ i ∈ Finset.range k, b i
  have hqpos (k : ℕ) (hk : k ≤ n) : 0 < q k := div_pos
    (Finset.prod_pos (fun i hi => ha i ((Finset.mem_range.mp hi).trans_le hk))) (pow_pos hT _)
  have hp (k : ℕ) (hk : k ≤ n) : Real.log (q k) = p k := by
    have hqEq : (∏ i ∈ Finset.range k, a i / T) = q k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [← hqEq]
    exact Real.log_prod (fun i hi => (div_pos (ha i ((Finset.mem_range.mp hi).trans_le hk)) hT).ne')
  have hpN : p n ≤ 0 := by
    have hqN : q n ≤ 1 := (div_le_iff₀ (pow_pos hT _)).2 (by simpa only [one_mul] using hAll)
    rw [← hp n le_rfl, ← Real.log_one]
    exact (Real.log_le_log_iff (hqpos n le_rfl) zero_lt_one).2 hqN
  let ell : ℝ := -(n : ℝ) * Real.log 2
  have hell : ell ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.log_nonneg (by norm_num))
  have hhalf : Real.log ((1 / 2 : ℝ)^n) = ell := by
    rw [Real.log_pow, one_div, Real.log_inv]
    dsimp [ell]
    ring
  have hpJ : ell < p j := by
    have hqJ : (1 / 2 : ℝ)^n < q j := (lt_div_iff₀ (pow_pos hT _)).2 hHard
    rw [← hhalf, ← hp j hjn.le]
    exact (Real.log_lt_log_iff (by positivity) (hqpos j hjn.le)).2 hqJ
  have hbmono (i k : ℕ) (hik : i ≤ k) (hkn : k < n) : b i ≤ b k :=
    (Real.log_le_log_iff (div_pos (ha i (hik.trans_lt hkn)) hT)
      (div_pos (ha k hkn) hT)).2 (div_le_div_of_nonneg_right (hmono i k hik hkn) hT.le)
  have hIco {u v : ℕ} (huv : u ≤ v) :
      (∑ i ∈ Finset.Ico u v, b i) = p v - p u := by
    have h := Finset.sum_range_add_sum_Ico b huv
    dsimp [p]
    linarith
  have hpair : (∑ i ∈ Finset.Ico s j, ∑ _ ∈ Finset.Ico j n, b i) ≤
      ∑ _ ∈ Finset.Ico s j, ∑ k ∈ Finset.Ico j n, b k := by
    exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun k hk =>
      hbmono i k ((Finset.mem_Ico.mp hi).2.le.trans (Finset.mem_Ico.mp hk).1)
        (Finset.mem_Ico.mp hk).2))
  have hLeft : (∑ i ∈ Finset.Ico s j, ∑ _ ∈ Finset.Ico j n, b i) =
      ((n : ℝ) - j) * (p j - p s) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hjn.le]
    rw [← Finset.mul_sum, hIco hsj]
  have hRight : (∑ _ ∈ Finset.Ico s j, ∑ k ∈ Finset.Ico j n, b k) =
      ((j : ℝ) - s) * (p n - p j) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hsj, hIco hjn.le]
  rw [hLeft, hRight] at hpair
  have hJR : 0 ≤ (j : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hsj)
  have hNR : 0 ≤ (n : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hsn)
  have hNJ : 0 < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjn)
  have hcompare : ((n : ℝ) - s) * p j ≤ ((n : ℝ) - j) * p s := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hJR hpN]
  have hcastJ : 2 * (j : ℝ) < n := by exact_mod_cast hj
  have hSnonneg : 0 ≤ (s : ℝ) := by positivity
  have hlength : (n : ℝ) - s ≤ 2 * ((n : ℝ) - j) := by linarith
  have hscale : ((n : ℝ) - j) * (2 * ell) ≤ ((n : ℝ) - j) * p s := calc
    _ = (2 * ((n : ℝ) - j)) * ell := by ring
    _ ≤ ((n : ℝ) - s) * ell := mul_le_mul_of_nonpos_right hlength hell
    _ ≤ ((n : ℝ) - s) * p j := mul_le_mul_of_nonneg_left hpJ.le hNR
    _ ≤ _ := hcompare
  have hpS : 2 * ell ≤ p s := le_of_mul_le_mul_left hscale hNJ
  have hquarter : Real.log ((1 / 4 : ℝ)^n) = 2 * ell := by
    rw [Real.log_pow, one_div, Real.log_inv, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    dsimp [ell]
    ring
  apply (le_div_iff₀ (pow_pos hT s)).1
  apply (Real.log_le_log_iff (by positivity) (hqpos s hsn)).1
  rw [hquarter, hp s hsn]
  exact hpS

/-- The actual low-rank covering counts now instantiate the collision
module. The positive initial-product estimate (4) and the large normal
sample lower bound are still explicit inputs. -/
theorem moderate_volume_slice_of_initial_minima_products (K : Set (Space n))
    (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {T : ℝ} (hT : 1 ≤ T) (hvol : T ≤ (16 : ℝ)^n)
    (S P : Finset (Grid n)) (hzero : 0 ∈ P) (hP : ∀ x ∈ P, realGrid x ∈ K)
    (hS : ∀ u ∈ S, ShortNormal K ((2 : ℝ)^16 * T) u)
    (hN : ((2 : ℝ)^16)^n ≤ (S.card : ℝ))
    (j : ℕ) (hj : 2 * j ≤ n)
    (hInit : ∀ s ≤ j, (1 / 4 : ℝ)^n * T^s ≤ initialMinimaProduct (closedPolar K) s) :
    ∃ W : Submodule ℝ (Space n), R193UpperCollision.LatticeSpanned W ∧
      Module.finrank ℝ W = j ∧ Module.finrank ℝ (R193UpperCollision.centralSection W) = n - j ∧
      (P.card : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((P.filter (fun x => realGrid x ∈ R193UpperCollision.centralSection W)).card : ℝ) := by
  apply R193UpperCollision.moderate_volume_slice_of_lattice_counts K hT hvol S P
    hzero hP hS hN j hj
  intro W _ hW
  obtain ⟨B, hB, hcard⟩ := exists_polar_low_rank_cover K hK hOrigin hSym hSpan W
    (by norm_num : 1 ≤ (2 : ℝ)^16) (zero_lt_one.trans_le hT)
    (fun s hs => hInit s (hs.trans hW.le))
  exact ⟨B, fun z hz hs => (hB z).mpr ⟨hz, hs⟩, hcard⟩

/-- For the genuine ambient polar minima, the total-product estimate and
the large initial product hypothesis imply every short prefix bound (4). -/
theorem polar_initial_products_of_total_and_hard_case {K : Set (Space n)}
    (hK : IsCompact K) (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {T : ℝ} (hT : 0 < T) {j : ℕ} (hj : 2 * j < n)
    (hAll : initialMinimaProduct (closedPolar K) n ≤ T^n)
    (hHard : (1 / 2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j) :
    ∀ s ≤ j, (1 / 4 : ℝ)^n * T^s ≤ initialMinimaProduct (closedPolar K) s := by
  exact short_initial_products_of_total_and_hard_case (successiveMinimum (closedPolar K)) hj hT
    (fun i hi => zero_lt_one.trans_le (polar_successiveMinimum_one_le hSym hK hSpan hi))
    (fun _ _ hij hj' => successiveMinimum_le_successiveMinimum (closedPolar K) hij
      (rankRadii_polar_nonempty hSym hK hj')) hAll hHard

/-- The polar total-product premise implies the scale is at least one. -/
theorem one_le_scale_of_polar_product {K : Set (Space n)} (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (hAll : initialMinimaProduct (closedPolar K) n ≤ T^n) : 1 ≤ T := by
  have hOne : 1 ≤ initialMinimaProduct (closedPolar K) n :=
    Finset.one_le_prod₀ (fun i hi => polar_successiveMinimum_one_le hSym hK hSpan (Finset.mem_range.mp hi))
  by_contra! hsmall
  exact (pow_lt_one₀ hT.le hsmall hn.ne').not_ge (hOne.trans hAll)

/-- The finite lattice-point list of a body within a coordinate bound. -/
noncomputable def bodyLatticePoints (K : Set (Space n)) (M : ℝ) : Finset (Grid n) :=
  (integerBox n ⌈M⌉).filter fun z => realGrid z ∈ K

theorem mem_bodyLatticePoints_iff {K : Set (Space n)} {M : ℝ}
    (hOuter : ∀ x ∈ K, ∀ i, |x i| ≤ M) (z : Grid n) :
    z ∈ bodyLatticePoints K M ↔ realGrid z ∈ K := by
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    refine Finset.mem_filter.mpr ⟨mem_integerBox.mpr ?_, hz⟩
    intro i
    have hAbs : |(z i : ℝ)| ≤ M := hOuter (realGrid z) hz i
    exact_mod_cast hAbs.trans (Int.le_ceil M)

/-- Moderate-volume R193 in the actual standard lattice, in the hard
product branch. Only the total polar minima product (2) and the large
sample-size bound are imported as estimates. The points counted on both
sides are the entire indicated real lattice sets, not chosen subsets. -/
theorem moderate_volume_actual_slice_of_total_product_and_sample (K : Set (Space n))
    (hK : IsCompact K) (hOrigin : (0 : Space n) ∈ interior K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hSpan : SpansWithLatticePoints K)
    {T : ℝ} (hT : 0 < T) (hvol : T ≤ (16 : ℝ)^n)
    (j : ℕ) (hj : 2 * j < n)
    (hAll : initialMinimaProduct (closedPolar K) n ≤ T^n)
    (hHard : (1 / 2 : ℝ)^n * T^j < initialMinimaProduct (closedPolar K) j)
    (hN : ((2 : ℝ)^16)^n ≤
      (((((2 : ℝ)^16 * T) • closedPolar K) ∩ Set.range (@realGrid n)).ncard : ℝ)) :
    ∃ W : Submodule ℝ (Space n), R193UpperCollision.LatticeSpanned W ∧
      Module.finrank ℝ W = j ∧ Module.finrank ℝ (R193UpperCollision.centralSection W) = n - j ∧
      ((K ∩ Set.range (@realGrid n)).ncard : ℝ) ≤ (6 * ((2 : ℝ)^16 * T))^j *
        ((K ∩ (R193UpperCollision.centralSection W : Set (Space n)) ∩
          Set.range (@realGrid n)).ncard : ℝ) := by
  obtain ⟨eps, heps, hInner⟩ := exists_inner_coordinate_points hOrigin
  obtain ⟨M, _, hOuter⟩ := exists_outer_coordinate_bound hK
  let R : ℝ := (2 : ℝ)^16 * T
  have hR : 0 < R := by dsimp [R]; positivity
  let S := polarLatticePoints K (⊤ : Submodule ℝ (Space n)) R eps
  let P := bodyLatticePoints K M
  have hPfull : ∀ z, z ∈ P ↔ realGrid z ∈ K := mem_bodyLatticePoints_iff hOuter
  have hSshort : ∀ u ∈ S, ShortNormal K R u := fun u hu =>
    ((mem_polarLatticePoints_iff_shortNormal K ⊤ R heps hInner u).mp hu).2
  have hSCard : S.card = ((R • closedPolar K) ∩ Set.range (@realGrid n)).ncard := by
    simpa [S] using card_polarLatticePoints_eq_ncard K hSym (⊤ : Submodule ℝ (Space n))
      hR heps hInner
  have hScount : ((2 : ℝ)^16)^n ≤ (S.card : ℝ) := by
    rw [hSCard]
    exact hN
  have hPzero : 0 ∈ P := by
    apply (hPfull 0).mpr
    rw [R193UpperCollision.realGrid_zero]
    exact interior_subset hOrigin
  have hInit := polar_initial_products_of_total_and_hard_case hK hSym hSpan hT hj hAll hHard
  have hT1 := one_le_scale_of_polar_product hK hSym hSpan (by omega : 0 < n) hT hAll
  obtain ⟨W, hW, hdim, hsec, hcount⟩ := moderate_volume_slice_of_initial_minima_products K hK
    hOrigin hSym hSpan hT1 hvol S P hPzero (fun x hx => (hPfull x).mp hx) hSshort hScount j hj.le hInit
  have hPCard : P.card = (K ∩ Set.range (@realGrid n)).ncard := by
    simpa [R193UpperCollision.centralSection] using
      R193UpperCollision.card_sectionPoints_eq_ncard K P hPfull (⊥ : Submodule ℝ (Space n))
  refine ⟨W, hW, hdim, hsec, ?_⟩
  rw [← hPCard, ← R193UpperCollision.card_sectionPoints_eq_ncard K P hPfull W,
    R193UpperCollision.sectionPoints_eq_filter_centralSection]
  exact hcount

end KiwiLean.R193Minima
