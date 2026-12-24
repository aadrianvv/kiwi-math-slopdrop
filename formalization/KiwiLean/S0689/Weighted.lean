module

public import KiwiLean.S0689.General
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.Normed.Group.Basic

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

theorem weightTerm_nsmul (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) (i : ℕ) :
    weightTerm A (n • k) i = (n : ℝ) * weightTerm A k i := by
  simp [weightTerm, abs_mul]
  ring

theorem weightTerm_zsmul (A : PositiveWeights) (k : ℕ → ℤ) (n : ℤ) (i : ℕ) :
    weightTerm A (n • k) i = |(n : ℝ)| * weightTerm A k i := by
  simp [weightTerm, abs_mul]
  ring

theorem summableWeighted_nsmul {A : PositiveWeights} {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (n : ℕ) : SummableWeighted A (n • k) := by
  unfold SummableWeighted
  rw [show weightTerm A (n • k) = fun i ↦ (n : ℝ) * weightTerm A k i by
    funext i
    exact weightTerm_nsmul A k n i]
  exact Summable.mul_left (n : ℝ) hk

theorem summableWeighted_zsmul {A : PositiveWeights} {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (n : ℤ) : SummableWeighted A (n • k) := by
  unfold SummableWeighted
  rw [show weightTerm A (n • k) = fun i ↦ |(n : ℝ)| * weightTerm A k i by
    funext i
    exact weightTerm_zsmul A k n i]
  exact Summable.mul_left |(n : ℝ)| hk

structure Seq (A : PositiveWeights) where
  val : ℕ → ℤ
  property : SummableWeighted A val

namespace Seq

@[ext] theorem ext {A : PositiveWeights} {x y : Seq A} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all

instance (A : PositiveWeights) : AddCommGroup (Seq A) where
  zero := ⟨0, summableWeighted_zero A⟩
  add x y := ⟨x.val + y.val, summableWeighted_add x.property y.property⟩
  neg x := ⟨-x.val, summableWeighted_neg x.property⟩
  nsmul n x := ⟨n • x.val, summableWeighted_nsmul x.property n⟩
  zsmul n x := ⟨n • x.val, summableWeighted_zsmul x.property n⟩
  sub x y := ⟨x.val - y.val, summableWeighted_sub x.property y.property⟩
  add_assoc x y z := Seq.ext (add_assoc x.val y.val z.val)
  zero_add x := Seq.ext (zero_add x.val)
  add_zero x := Seq.ext (add_zero x.val)
  nsmul_zero x := Seq.ext (zero_nsmul x.val)
  nsmul_succ n x := Seq.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := Seq.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := Seq.ext (zero_zsmul x.val)
  zsmul_succ' n x := Seq.ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := Seq.ext (negSucc_zsmul x.val n)
  neg_add_cancel x := Seq.ext (neg_add_cancel x.val)
  add_comm x y := Seq.ext (add_comm x.val y.val)

@[simp] theorem val_zero (A : PositiveWeights) : (0 : Seq A).val = 0 := rfl
@[simp] theorem val_add (A : PositiveWeights) (x y : Seq A) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (A : PositiveWeights) (x : Seq A) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (A : PositiveWeights) (x y : Seq A) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_nsmul (A : PositiveWeights) (n : ℕ) (x : Seq A) : (n • x).val = n • x.val := rfl
@[simp] theorem val_zsmul (A : PositiveWeights) (n : ℤ) (x : Seq A) : (n • x).val = n • x.val := rfl

end Seq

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
    apply Seq.ext
    have hs : SummableWeighted A (fun i ↦ x.1 i - y.1 i) :=
      summableWeighted_sub x.2 y.2
    have hz := (weightedNorm_eq_zero_iff hs).mp h
    funext i
    have hi := congrFun hz i
    dsimp at hi
    omega

instance (A : PositiveWeights) : Norm (Seq A) where
  norm x := weightedNorm A x.val

instance (A : PositiveWeights) : NormedAddCommGroup (Seq A) :=
  NormedAddCommGroup.mk (fun x y ↦ by
    change weightedNorm A (fun i ↦ x.val i - y.val i) = weightedNorm A (-x + y).val
    rw [show -x + y = -(x - y) by abel]
    rw [Seq.val_neg, weightedNorm_neg, Seq.val_sub]
    apply congrArg (weightedNorm A)
    funext i
    rfl)

@[simp] theorem norm_seq (A : PositiveWeights) (x : Seq A) :
    ‖x‖ = weightedNorm A x.val := rfl

def ofFinsupp (A : PositiveWeights) (c : ℕ →₀ ℤ) : Seq A :=
  ⟨fun i ↦ c i, by
    apply summable_of_ne_finset_zero (s := c.support)
    intro i hi
    simp [weightTerm, Finsupp.notMem_support_iff.mp hi]⟩

@[simp] theorem ofFinsupp_zero (A : PositiveWeights) : ofFinsupp A 0 = 0 := by
  apply Seq.ext
  funext i
  rfl

@[simp] theorem ofFinsupp_add (A : PositiveWeights) (c d : ℕ →₀ ℤ) :
    ofFinsupp A (c + d) = ofFinsupp A c + ofFinsupp A d := by
  apply Seq.ext
  funext i
  rfl

@[simp] theorem ofFinsupp_neg (A : PositiveWeights) (c : ℕ →₀ ℤ) :
    ofFinsupp A (-c) = -ofFinsupp A c := by
  apply Seq.ext
  funext i
  rfl

@[simp] theorem ofFinsupp_sub (A : PositiveWeights) (c d : ℕ →₀ ℤ) :
    ofFinsupp A (c - d) = ofFinsupp A c - ofFinsupp A d := by
  apply Seq.ext
  funext i
  rfl

theorem ofFinsupp_injective (A : PositiveWeights) :
    Function.Injective (ofFinsupp A) := by
  intro c d h
  apply Finsupp.ext
  intro i
  have hval := congrArg Seq.val h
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

open Filter Finset
open scoped Topology

def tailNorm (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' i, weightTerm A k (i + n)

theorem tailNorm_eq_tsum_compl_range (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) :
    tailNorm A k n = ∑' x : {x // x ∉ range n}, weightTerm A k x := by
  unfold tailNorm
  simpa only [coe_notMemRangeEquiv_symm] using
    (Equiv.tsum_eq (notMemRangeEquiv n).symm
      (fun x : {x // x ∉ range n} ↦ weightTerm A k x.1))

theorem tendsto_tailNorm (A : PositiveWeights) (k : ℕ → ℤ) :
    Tendsto (tailNorm A k) atTop (𝓝 0) := by
  have h := (tendsto_tsum_compl_atTop_zero (weightTerm A k)).comp
    Filter.tendsto_finset_range
  apply h.congr'
  filter_upwards [] with n
  simp only [Function.comp_apply]
  exact (tailNorm_eq_tsum_compl_range A k n).symm

def head (_A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) : ℕ → ℤ :=
  fun i ↦ if i < n then k i else 0

theorem summableWeighted_head (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) :
    SummableWeighted A (head A k n) := by
  apply summable_of_ne_finset_zero (s := range n)
  intro i hi
  have hin : ¬i < n := by simpa using hi
  simp [weightTerm, head, hin]

def headSeq (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) : Seq A :=
  ⟨head A k n, summableWeighted_head A k n⟩

theorem dist_headSeq (A : PositiveWeights) {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (n : ℕ) :
    dist (headSeq A k n) ⟨k, hk⟩ = tailNorm A k n := by
  rw [dist_comm]
  change weightedNorm A (fun i ↦ k i - head A k n i) = _
  let d : ℕ → ℤ := fun i ↦ k i - head A k n i
  have hd : SummableWeighted A d :=
    summableWeighted_sub hk (summableWeighted_head A k n)
  have hsplit := Summable.sum_add_tsum_nat_add n hd
  have hzero : ∑ i ∈ range n, weightTerm A d i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    simp [d, head, hin, weightTerm]
  have hshift : (fun i ↦ weightTerm A d (i + n)) =
      (fun i ↦ weightTerm A k (i + n)) := by
    funext i
    have hin : ¬i + n < n := by omega
    simp [d, head, hin, weightTerm]
  change (∑' i, weightTerm A d i) = tailNorm A k n
  unfold tailNorm
  rw [← hsplit, hzero, hshift, zero_add]

theorem tendsto_headSeq (A : PositiveWeights) (x : Seq A) :
    Tendsto (fun n ↦ headSeq A x.1 n) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply (tendsto_tailNorm A x.1).congr'
  filter_upwards [] with n
  rw [dist_headSeq A x.2 n]

def headFinsupp (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) : ℕ →₀ ℤ :=
  Finsupp.onFinset (range n) (head A k n) (by
    intro a ha
    by_contra h
    have han : ¬a < n := by simpa using h
    simp [head, han] at ha)

@[simp] theorem ofFinsupp_headFinsupp (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) :
    ofFinsupp A (headFinsupp A k n) = headSeq A k n := by
  apply Seq.ext
  funext i
  simp [ofFinsupp, headFinsupp, headSeq]

theorem tendsto_ofFinsupp_headFinsupp (A : PositiveWeights) (x : Seq A) :
    Tendsto (fun n ↦ ofFinsupp A (headFinsupp A x.1 n)) atTop (𝓝 x) := by
  simpa only [ofFinsupp_headFinsupp] using tendsto_headSeq A x

theorem exists_ofFinsupp_dist_lt (A : PositiveWeights) (x : Seq A)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ →₀ ℤ, dist (ofFinsupp A c) x < ε := by
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp
    (tendsto_ofFinsupp_headFinsupp A x)) ε hε
  exact ⟨headFinsupp A x.1 n, hn n le_rfl⟩

end

end KiwiLean.S0689.Weighted
