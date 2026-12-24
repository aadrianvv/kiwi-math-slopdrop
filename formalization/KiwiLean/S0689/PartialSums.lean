module

public import KiwiLean.S0689.Weighted

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Filter Finset Function Topology
open scoped Topology

def partialSum (p : ℕ → ℤ) (k : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (k i : ℝ) * (p i : ℝ)

theorem sum_Ico_weightTerm_le_tailNorm (A : PositiveWeights) {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (J n : ℕ) :
    (∑ j ∈ Ico J n, weightTerm A k j) ≤ tailNorm A k J := by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold tailNorm
  have hs : Summable (fun i ↦ weightTerm A k (i + J)) :=
    (summable_nat_add_iff J).mpr hk
  have h := Summable.sum_le_tsum (f := fun i ↦ weightTerm A k (i + J))
    (range (n - J)) (fun i _ ↦ weightTerm_nonneg A k (i + J)) hs
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.add_comm]

theorem tailNorm_nonneg (A : PositiveWeights) (k : ℕ → ℤ) (J : ℕ) :
    0 ≤ tailNorm A k J := by
  unfold tailNorm
  exact tsum_nonneg (fun i ↦ weightTerm_nonneg A k (i + J))

theorem abs_sum_Ico_div_le_tailNorm
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {k : ℕ → ℤ}
    (hp : ∀ j, 0 < p j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hk : SummableWeighted A k) (J n : ℕ) :
    |(∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ))| / (p n : ℝ) ≤ M * tailNorm A k J := by
  have hsum := General.abs_sum_le_mul_cost (p := p) (a := A.coeff) (M := M) (i := n)
    hp (fun j hj ↦ hratio j n hj) (Ico J n) (fun j hj ↦ (Finset.mem_Ico.mp hj).2) k
  have hcost : (∑ j ∈ Ico J n, A.coeff j * |(k j : ℝ)|) ≤ tailNorm A k J := by
    simpa only [weightTerm] using sum_Ico_weightTerm_le_tailNorm A hk J n
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hp n
  apply (div_le_iff₀ hpn).mpr
  calc
    |(∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ))| ≤
        (M * (p n : ℝ)) * (∑ j ∈ Ico J n, A.coeff j * |(k j : ℝ)|) := hsum
    _ ≤ (M * (p n : ℝ)) * tailNorm A k J :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = M * tailNorm A k J * (p n : ℝ) := by ring

theorem abs_partialSum_le_mul_representationCost
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp : ∀ j, 0 < p j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (c : ℕ →₀ ℤ) (n : ℕ) :
    |partialSum p (fun i ↦ c i) n| ≤
      (M * (p n : ℝ)) * General.representationCost A.coeff c := by
  have hsum := General.abs_sum_le_mul_cost (p := p) (a := A.coeff) (M := M) (i := n)
    hp (fun j hj ↦ hratio j n hj) (range n) (fun j hj ↦ Finset.mem_range.mp hj)
    (fun i ↦ c i)
  have hcost : (∑ j ∈ range n, A.coeff j * |(c j : ℝ)|) ≤
      General.representationCost A.coeff c := by
    rw [General.representationCost_eq_sum_real]
    let s : Finset ℕ := range n ∪ c.support
    have hsub : c.support ⊆ s := Finset.subset_union_right
    have heq : (∑ j ∈ c.support, A.coeff j * |(c j : ℝ)|) =
        ∑ j ∈ s, A.coeff j * |(c j : ℝ)| := by
      apply Finset.sum_subset hsub
      intro i hi hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intro i hi hnot
    exact mul_nonneg (A.pos i).le (abs_nonneg _)
  exact hsum.trans (mul_le_mul_of_nonneg_left hcost
    (mul_nonneg hM.le (by exact_mod_cast (hp n).le)))

theorem abs_partialSum_div_lt_of_cost_lt
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp : ∀ j, 0 < p j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (c : ℕ →₀ ℤ) (n : ℕ) {ε : ℝ}
    (hcost : General.representationCost A.coeff c < ε) (hMε : M * ε < 1 / 8) :
    |partialSum p (fun i ↦ c i) n| / (p n : ℝ) < 1 / 8 := by
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hp n
  have hfactor : 0 < M * (p n : ℝ) := mul_pos hM hpn
  apply (div_lt_iff₀ hpn).mpr
  calc
    |partialSum p (fun i ↦ c i) n| ≤
        (M * (p n : ℝ)) * General.representationCost A.coeff c :=
      abs_partialSum_le_mul_representationCost hp hM hratio c n
    _ < (M * (p n : ℝ)) * ε := mul_lt_mul_of_pos_left hcost hfactor
    _ = (p n : ℝ) * (M * ε) := by ring
    _ < (p n : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hMε hpn
    _ = 1 / 8 * (p n : ℝ) := by ring

theorem tailNorm_le_weightedNorm (A : PositiveWeights) {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (n : ℕ) : tailNorm A k n ≤ weightedNorm A k := by
  rw [tailNorm_eq_tsum_compl_range]
  unfold weightedNorm
  exact Summable.tsum_subtype_le (weightTerm A k) {x | x ∉ range n}
    (fun i ↦ weightTerm_nonneg A k i) hk

theorem tailNorm_le_representationCost (A : PositiveWeights) (c : ℕ →₀ ℤ) (n : ℕ) :
    tailNorm A (fun i ↦ c i) n ≤ General.representationCost A.coeff c := by
  calc
    tailNorm A (fun i ↦ c i) n ≤ weightedNorm A (fun i ↦ c i) :=
      tailNorm_le_weightedNorm A (ofFinsupp A c).property n
    _ = General.representationCost A.coeff c := weightedNorm_ofFinsupp A c

theorem one_add_le_of_strictMono_int {p : ℕ → ℤ} (hp0 : p 0 = 1)
    (hp : StrictMono p) (n : ℕ) : ((n + 1 : ℕ) : ℤ) ≤ p n := by
  induction n with
  | zero => simp [hp0]
  | succ n ih =>
      have h : p n < p (n + 1) := hp (by omega)
      push_cast
      omega

theorem tendsto_cast_of_strictMono_int {p : ℕ → ℤ} (hp0 : p 0 = 1)
    (hp : StrictMono p) : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ ?_) hnat
  have h := one_add_le_of_strictMono_int hp0 hp n
  have h' : n ≤ p n := by omega
  exact_mod_cast h'

theorem tendsto_partialSum_div
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {k : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hk : SummableWeighted A k) :
    Tendsto (fun n ↦ partialSum p k n / (p n : ℝ)) atTop (𝓝 0) := by
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (tendsto_tailNorm A k)
    (ε / (2 * M)) (by positivity)
  have hJ0 := hJ J le_rfl
  have hnonneg : 0 ≤ tailNorm A k J := tailNorm_nonneg A k J
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hJ0
  have htailSmall : M * tailNorm A k J < ε / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp hJ0
    nlinarith
  let C : ℝ := ∑ i ∈ range J, (k i : ℝ) * (p i : ℝ)
  have hinitial : Tendsto (fun n ↦ C / (p n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_cast_of_strictMono_int hp0 hp)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinitial (ε / 2) (half_pos hε)
  refine ⟨max N J, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hJn : J ≤ n := (le_max_right _ _).trans hn
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hppos n
  have hhead := hN n hNn
  rw [Real.dist_eq, sub_zero] at hhead
  have htail := abs_sum_Ico_div_le_tailNorm (p := p) (A := A) (M := M)
    hppos hM hratio hk J n
  have htail' : |(∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ)) / (p n : ℝ)| ≤
      M * tailNorm A k J := by
    rw [abs_div, abs_of_pos hpn]
    exact htail
  rw [Real.dist_eq, sub_zero]
  have hsplit : partialSum p k n / (p n : ℝ) = C / (p n : ℝ) +
      (∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ)) / (p n : ℝ) := by
    dsimp [partialSum, C]
    rw [← Finset.sum_range_add_sum_Ico _ hJn, add_div]
  rw [hsplit]
  calc
    |C / (p n : ℝ) + (∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ)) / (p n : ℝ)| ≤
        |C / (p n : ℝ)| + |(∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ)) / (p n : ℝ)| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hhead (htail'.trans_lt htailSmall)
    _ = ε := by ring

def intPartialSum (p : ℕ → ℤ) (k : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, k i * p i

theorem cast_intPartialSum (p : ℕ → ℤ) (k : ℕ → ℤ) (n : ℕ) :
    (intPartialSum p k n : ℝ) = partialSum p k n := by
  unfold intPartialSum partialSum
  push_cast
  rfl

def IsGreedyCutoff (p : ℕ → ℤ) (A : PositiveWeights) (k : ℕ → ℤ) (ε : ℝ) (n : ℕ) : Prop :=
  |(intPartialSum p k n : ℝ)| < (p n : ℝ) / 8 ∧ tailNorm A k n < ε

theorem eventually_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {k : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hk : SummableWeighted A k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsGreedyCutoff p A k ε n := by
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_partialSum_div hp0 hp hM hratio hk) (1 / 8) (by norm_num)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_tailNorm A k) ε hε
  refine eventually_atTop.mpr ⟨max N K, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hKn : K ≤ n := (le_max_right _ _).trans hn
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hppos n
  have hhead := hN n hNn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpn] at hhead
  have hpartial : |(intPartialSum p k n : ℝ)| < (p n : ℝ) / 8 := by
    rw [cast_intPartialSum]
    have h := (div_lt_iff₀ hpn).mp hhead
    nlinarith
  have htail : tailNorm A k n < ε := by
    have h := hK n hKn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tailNorm_nonneg A k n)] at h
  exact ⟨hpartial, htail⟩

theorem exists_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {k : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hk : SummableWeighted A k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, IsGreedyCutoff p A k ε n := by
  exact (eventually_isGreedyCutoff hp0 hp hM hratio hk hε).exists

theorem isGreedyCutoff_of_cost_lt
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp : ∀ j, 0 < p j) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (c : ℕ →₀ ℤ) {ε : ℝ}
    (hcost : General.representationCost A.coeff c < ε) (hMε : M * ε < 1 / 8) (n : ℕ) :
    IsGreedyCutoff p A (fun i ↦ c i) ε n := by
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hp n
  rw [IsGreedyCutoff]
  constructor
  · rw [cast_intPartialSum]
    have h := (div_lt_iff₀ hpn).mp
      (abs_partialSum_div_lt_of_cost_lt hp hM hratio c n hcost hMε)
    nlinarith
  · exact (tailNorm_le_representationCost A c n).trans_lt hcost

end

end KiwiLean.S0689.Weighted
