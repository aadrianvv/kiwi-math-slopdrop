module

public import KiwiLean.S0689.General
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Defs

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

structure PositiveWeights where
  coeff : ℕ → ℝ
  pos : ∀ i, 0 < coeff i

def weightTerm (A : PositiveWeights) (k : ℕ → ℤ) (i : ℕ) : ℝ :=
  A.coeff i * |(k i : ℝ)|

def SummableWeighted (A : PositiveWeights) (k : ℕ → ℤ) : Prop :=
  Summable (weightTerm A k)

def weightedNorm (A : PositiveWeights) (k : ℕ → ℤ) : ℝ :=
  ∑' i, weightTerm A k i

theorem weightTerm_nonneg (A : PositiveWeights) (k : ℕ → ℤ) (i : ℕ) :
    0 ≤ weightTerm A k i := by
  exact mul_nonneg (A.pos i).le (abs_nonneg _)

theorem weightTerm_add_le (A : PositiveWeights) (k l : ℕ → ℤ) (i : ℕ) :
    weightTerm A (k + l) i ≤ weightTerm A k i + weightTerm A l i := by
  unfold weightTerm
  rw [Pi.add_apply]
  push_cast
  calc
    A.coeff i * |(k i : ℝ) + (l i : ℝ)| ≤
        A.coeff i * (|(k i : ℝ)| + |(l i : ℝ)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (A.pos i).le
    _ = A.coeff i * |(k i : ℝ)| + A.coeff i * |(l i : ℝ)| := by ring

theorem weightTerm_neg (A : PositiveWeights) (k : ℕ → ℤ) (i : ℕ) :
    weightTerm A (-k) i = weightTerm A k i := by
  simp [weightTerm]

theorem summableWeighted_zero (A : PositiveWeights) : SummableWeighted A 0 := by
  unfold SummableWeighted weightTerm
  simp

theorem summableWeighted_add {A : PositiveWeights} {k l : ℕ → ℤ}
    (hk : SummableWeighted A k) (hl : SummableWeighted A l) :
    SummableWeighted A (k + l) := by
  exact Summable.of_nonneg_of_le (weightTerm_nonneg A (k + l))
    (weightTerm_add_le A k l) (hk.add hl)

theorem summableWeighted_neg {A : PositiveWeights} {k : ℕ → ℤ}
    (hk : SummableWeighted A k) : SummableWeighted A (-k) := by
  apply hk.congr
  intro i
  exact (weightTerm_neg A k i).symm

theorem summableWeighted_sub {A : PositiveWeights} {k l : ℕ → ℤ}
    (hk : SummableWeighted A k) (hl : SummableWeighted A l) :
    SummableWeighted A (k - l) := by
  simpa only [sub_eq_add_neg] using summableWeighted_add hk (summableWeighted_neg hl)

def weightedSeqSubgroup (A : PositiveWeights) : AddSubgroup (ℕ → ℤ) where
  carrier := {k | SummableWeighted A k}
  zero_mem' := summableWeighted_zero A
  add_mem' := summableWeighted_add
  neg_mem' := summableWeighted_neg

abbrev Seq (A : PositiveWeights) := weightedSeqSubgroup A

theorem weightedNorm_nonneg (A : PositiveWeights) (k : ℕ → ℤ) :
    0 ≤ weightedNorm A k := by
  exact tsum_nonneg (weightTerm_nonneg A k)

@[simp] theorem weightedNorm_zero (A : PositiveWeights) : weightedNorm A 0 = 0 := by
  simp [weightedNorm, weightTerm]

theorem weightedNorm_neg (A : PositiveWeights) (k : ℕ → ℤ) :
    weightedNorm A (-k) = weightedNorm A k := by
  unfold weightedNorm
  apply tsum_congr
  intro i
  exact weightTerm_neg A k i

theorem weightedNorm_add_le {A : PositiveWeights} {k l : ℕ → ℤ}
    (hk : SummableWeighted A k) (hl : SummableWeighted A l) :
    weightedNorm A (k + l) ≤ weightedNorm A k + weightedNorm A l := by
  unfold weightedNorm
  calc
    (∑' i, weightTerm A (k + l) i) ≤ ∑' i, (weightTerm A k i + weightTerm A l i) :=
      Summable.tsum_le_tsum (weightTerm_add_le A k l)
        (summableWeighted_add hk hl) (hk.add hl)
    _ = (∑' i, weightTerm A k i) + ∑' i, weightTerm A l i := hk.tsum_add hl

theorem weightedNorm_sub_le {A : PositiveWeights} {k l : ℕ → ℤ}
    (hk : SummableWeighted A k) (hl : SummableWeighted A l) :
    weightedNorm A (k - l) ≤ weightedNorm A k + weightedNorm A l := by
  rw [sub_eq_add_neg]
  calc
    weightedNorm A (k + -l) ≤ weightedNorm A k + weightedNorm A (-l) :=
      weightedNorm_add_le hk (summableWeighted_neg hl)
    _ = weightedNorm A k + weightedNorm A l := by rw [weightedNorm_neg]

theorem weightedNorm_eq_zero_iff {A : PositiveWeights} {k : ℕ → ℤ}
    (hk : SummableWeighted A k) : weightedNorm A k = 0 ↔ k = 0 := by
  constructor
  · intro h
    unfold weightedNorm at h
    funext i
    have hle := hk.le_tsum i (fun j _ ↦ weightTerm_nonneg A k j)
    have hterm : weightTerm A k i = 0 := by
      apply le_antisymm _ (weightTerm_nonneg A k i)
      rw [h] at hle
      exact hle
    have habs : |(k i : ℝ)| = 0 := by
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (A.pos i))
    have hzero : (k i : ℝ) = 0 := abs_eq_zero.mp habs
    exact_mod_cast hzero
  · rintro rfl
    exact weightedNorm_zero A

instance (A : PositiveWeights) : MetricSpace (Seq A) where
  dist x y := weightedNorm A (fun i ↦ x.1 i - y.1 i)
  dist_self x := by
    simp [weightedNorm, weightTerm]
  dist_comm x y := by
    unfold weightedNorm
    apply tsum_congr
    intro i
    simp only [weightTerm]
    rw [show x.1 i - y.1 i = -(y.1 i - x.1 i) by abel]
    push_cast
    rw [abs_neg]
  dist_triangle x y z := by
    have h := weightedNorm_add_le (A := A)
      (k := fun i ↦ x.1 i - y.1 i) (l := fun i ↦ y.1 i - z.1 i)
      (summableWeighted_sub x.2 y.2) (summableWeighted_sub y.2 z.2)
    have heq : (fun i ↦ x.1 i - z.1 i) =
        (fun i ↦ x.1 i - y.1 i) + (fun i ↦ y.1 i - z.1 i) := by
      funext i
      change x.1 i - z.1 i = (x.1 i - y.1 i) + (y.1 i - z.1 i)
      abel
    rw [heq]
    exact h
  eq_of_dist_eq_zero {x y} h := by
    apply Subtype.ext
    have hs : SummableWeighted A (fun i ↦ x.1 i - y.1 i) :=
      summableWeighted_sub x.2 y.2
    have hz := (weightedNorm_eq_zero_iff hs).mp h
    funext i
    have hi := congrFun hz i
    dsimp at hi
    omega

def ofFinsupp (A : PositiveWeights) (c : ℕ →₀ ℤ) : Seq A :=
  ⟨fun i ↦ c i, by
    apply summable_of_ne_finset_zero (s := c.support)
    intro i hi
    simp [weightTerm, Finsupp.notMem_support_iff.mp hi]⟩

@[simp] theorem ofFinsupp_zero (A : PositiveWeights) : ofFinsupp A 0 = 0 := by
  apply Subtype.ext
  funext i
  simp [ofFinsupp]

@[simp] theorem ofFinsupp_add (A : PositiveWeights) (c d : ℕ →₀ ℤ) :
    ofFinsupp A (c + d) = ofFinsupp A c + ofFinsupp A d := by
  apply Subtype.ext
  funext i
  simp [ofFinsupp]

@[simp] theorem ofFinsupp_neg (A : PositiveWeights) (c : ℕ →₀ ℤ) :
    ofFinsupp A (-c) = -ofFinsupp A c := by
  apply Subtype.ext
  funext i
  simp [ofFinsupp]

@[simp] theorem ofFinsupp_sub (A : PositiveWeights) (c d : ℕ →₀ ℤ) :
    ofFinsupp A (c - d) = ofFinsupp A c - ofFinsupp A d := by
  apply Subtype.ext
  funext i
  simp [ofFinsupp]

theorem ofFinsupp_injective (A : PositiveWeights) :
    Function.Injective (ofFinsupp A) := by
  intro c d h
  apply Finsupp.ext
  intro i
  have hval := congrArg Subtype.val h
  exact congrFun hval i

theorem weightedNorm_ofFinsupp (A : PositiveWeights) (c : ℕ →₀ ℤ) :
    weightedNorm A (fun i ↦ c i) = General.representationCost A.coeff c := by
  rw [General.representationCost_eq_sum_real]
  unfold weightedNorm
  apply tsum_eq_sum (s := c.support)
  intro i hi
  simp [weightTerm, Finsupp.notMem_support_iff.mp hi]

theorem dist_ofFinsupp (A : PositiveWeights) (c d : ℕ →₀ ℤ) :
    dist (ofFinsupp A c) (ofFinsupp A d) = General.representationCost A.coeff (c - d) := by
  change weightedNorm A (fun i ↦ (ofFinsupp A c).1 i - (ofFinsupp A d).1 i) = _
  change weightedNorm A (fun i ↦ c i - d i) = _
  rw [show (fun i ↦ c i - d i) = (fun i ↦ (c - d) i) by
    funext i
    simp]
  exact weightedNorm_ofFinsupp A (c - d)

theorem one_div_M_le_dist_ofFinsupp_of_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {c d : ℕ →₀ ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hc : General.weightedSum p c = 0) (hd : General.weightedSum p d = 0) (hcd : c ≠ d) :
    1 / M ≤ dist (ofFinsupp A c) (ofFinsupp A d) := by
  rw [dist_ofFinsupp]
  exact General.one_div_M_le_representationCost_sub_of_relations
    hp0 hp A.pos hM hratio hc hd hcd

theorem exists_positive_uniform_distance_ofFinsupp_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d : ℕ →₀ ℤ,
      General.weightedSum p c = 0 → General.weightedSum p d = 0 → c ≠ d →
      ε ≤ dist (ofFinsupp A c) (ofFinsupp A d) := by
  refine ⟨1 / M, one_div_pos.mpr hM, ?_⟩
  intro c d hc hd hcd
  exact one_div_M_le_dist_ofFinsupp_of_relations hp0 hp hM hratio hc hd hcd

end

end KiwiLean.S0689.Weighted
