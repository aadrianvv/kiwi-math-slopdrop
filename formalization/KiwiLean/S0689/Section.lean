module

public import KiwiLean.S0689.Recovery
public import KiwiLean.S0689.Quotient

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Filter Finset Function Topology
open scoped Topology

@[simp] theorem ofFinsupp_apply (A : PositiveWeights) (c : ℕ →₀ ℤ) (i : ℕ) :
    (ofFinsupp A c).val i = c i := rfl

def windowFinsupp (A : PositiveWeights) (k : ℕ → ℤ) (n m : ℕ) : ℕ →₀ ℤ :=
  headFinsupp A k m - headFinsupp A k n

theorem weightedSum_headFinsupp (p : ℕ → ℤ) (A : PositiveWeights) (k : ℕ → ℤ) (n : ℕ) :
    General.weightedSum p (headFinsupp A k n) = intPartialSum p k n := by
  classical
  unfold General.weightedSum headFinsupp
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp)]
  rw [intPartialSum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [head, Finset.mem_range.mp hi]

@[simp] theorem windowFinsupp_apply (A : PositiveWeights) (k : ℕ → ℤ) (n m i : ℕ) :
    windowFinsupp A k n m i = (if i < m then k i else 0) - (if i < n then k i else 0) := by
  simp [windowFinsupp, headFinsupp, head]

theorem weightedSum_windowFinsupp (p : ℕ → ℤ) (A : PositiveWeights) (k : ℕ → ℤ) (n m : ℕ) :
    General.weightedSum p (windowFinsupp A k n m) =
      intPartialSum p k m - intPartialSum p k n := by
  rw [windowFinsupp, General.weightedSum_sub, weightedSum_headFinsupp, weightedSum_headFinsupp]

theorem intPartialSum_add_weightedSum_window (p : ℕ → ℤ) (A : PositiveWeights)
    (k : ℕ → ℤ) (n m : ℕ) :
    intPartialSum p k n + General.weightedSum p (windowFinsupp A k n m) =
      intPartialSum p k m := by
  rw [weightedSum_windowFinsupp]
  ring

theorem support_windowFinsupp_subset {A : PositiveWeights} {k : ℕ → ℤ} {n m : ℕ}
    (hnm : n ≤ m) : (windowFinsupp A k n m).support ⊆ Ico n m := by
  classical
  intro i hi
  have hne : windowFinsupp A k n m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [windowFinsupp_apply] at hne
  by_cases hin : i < n
  · have him : i < m := hin.trans_le hnm
    simp [hin, him] at hne
  · by_cases him : i < m
    · exact Finset.mem_Ico.mpr ⟨by omega, him⟩
    · simp [hin, him] at hne

theorem representationCost_windowFinsupp_le_tailNorm {A : PositiveWeights} {k : ℕ → ℤ}
    (hk : SummableWeighted A k) {n m : ℕ} (hnm : n ≤ m) :
    General.representationCost A.coeff (windowFinsupp A k n m) ≤ tailNorm A k n := by
  classical
  rw [General.representationCost_eq_sum_real]
  calc
    (∑ j ∈ (windowFinsupp A k n m).support, A.coeff j * |(windowFinsupp A k n m j : ℝ)|) ≤
        ∑ j ∈ Ico n m, A.coeff j * |(windowFinsupp A k n m j : ℝ)| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (support_windowFinsupp_subset hnm)
      intro i _ _
      exact mul_nonneg (A.pos i).le (abs_nonneg _)
    _ = ∑ j ∈ Ico n m, weightTerm A k j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : ¬j < n := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      have hjm : j < m := (Finset.mem_Ico.mp hj).2
      simp [windowFinsupp_apply, hjn, hjm, weightTerm]
    _ ≤ tailNorm A k n := sum_Ico_weightTerm_le_tailNorm A hk n m

def tailSeq (A : PositiveWeights) (x : Seq A) (n : ℕ) : Seq A :=
  x - headSeq A x.val n

@[simp] theorem tailSeq_apply (A : PositiveWeights) (x : Seq A) (n i : ℕ) :
    (tailSeq A x n).val i = if i < n then 0 else x.val i := by
  by_cases hi : i < n <;> simp [tailSeq, headSeq, head, hi]

noncomputable def greedySectionAt (p : ℕ → ℤ) (A : PositiveWeights)
    (hp0 : p 0 = 1) (hp : StrictMono p) (x : Seq A) (n : ℕ) : Seq A :=
  ofFinsupp A (strictGreedyExpansion p hp0 hp (intPartialSum p x.val n)) + tailSeq A x n

theorem strictGreedyExpansion_eq_greedyUpTo_of_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {x : Seq A} {ε : ℝ} {n : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p)
    (hn : IsGreedyCutoff p A x.val ε n) :
    strictGreedyExpansion p hp0 hp (intPartialSum p x.val n) =
      greedyUpTo p (intPartialSum p x.val n) n := by
  apply strictGreedyExpansion_eq_greedyUpTo_of_threshold hp0 hp
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  have hpn : 0 < (p n : ℝ) := by exact_mod_cast hppos n
  have hle : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
    exact_mod_cast hp.monotone (Nat.le_succ n)
  have hs := hn.1
  linarith

theorem support_strictGreedyExpansion_subset_range_of_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {x : Seq A} {ε : ℝ} {n : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p)
    (hn : IsGreedyCutoff p A x.val ε n) :
    (strictGreedyExpansion p hp0 hp (intPartialSum p x.val n)).support ⊆ range n := by
  rw [strictGreedyExpansion_eq_greedyUpTo_of_isGreedyCutoff hp0 hp hn]
  cases n with
  | zero => simp [intPartialSum, greedyUpTo]
  | succ n =>
      have hppos : ∀ j, 0 < p j := by
        intro j
        have h := hp.monotone (Nat.zero_le j)
        rw [hp0] at h
        omega
      have hpn : 0 < (p (n + 1) : ℝ) := by exact_mod_cast hppos (n + 1)
      have hs := hn.1
      rw [greedyUpTo_succ_eq_of_threshold hpn (by linarith)]
      intro i hi
      have hi' := support_greedyUpTo_subset p (intPartialSum p x.val (n + 1)) n hi
      simp only [Finset.mem_range] at hi' ⊢
      omega

theorem greedySectionAt_apply_of_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {x : Seq A} {ε : ℝ} {n i : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p)
    (hn : IsGreedyCutoff p A x.val ε n) :
    (greedySectionAt p A hp0 hp x n).val i =
      if i < n then strictGreedyExpansion p hp0 hp (intPartialSum p x.val n) i else x.val i := by
  by_cases hi : i < n
  · simp [greedySectionAt, hi]
  · have hni : n ≤ i := by omega
    have hmem : i ∉ (strictGreedyExpansion p hp0 hp (intPartialSum p x.val n)).support := by
      intro h
      have := support_strictGreedyExpansion_subset_range_of_isGreedyCutoff hp0 hp hn h
      simp only [Finset.mem_range] at this
      omega
    have hg : strictGreedyExpansion p hp0 hp (intPartialSum p x.val n) i = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    simp [greedySectionAt, hi, hg]

theorem strictGreedyExpansion_add_window_of_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ} {x : Seq A} {n m : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hn : IsGreedyCutoff p A x.val ε n) (hm : IsGreedyCutoff p A x.val ε m)
    (hnm : n ≤ m) (hMε : M * ε < 1 / 8) :
    strictGreedyExpansion p hp0 hp (intPartialSum p x.val m) =
      strictGreedyExpansion p hp0 hp (intPartialSum p x.val n) + windowFinsupp A x.val n m := by
  rw [strictGreedyExpansion_eq_greedyUpTo_of_isGreedyCutoff hp0 hp hm,
    strictGreedyExpansion_eq_greedyUpTo_of_isGreedyCutoff hp0 hp hn]
  conv_lhs => rw [← intPartialSum_add_weightedSum_window p A x.val n m]
  apply greedyUpTo_add_tail_of_cutoff hp0 hp hM hratio
  · intro j hj
    exact (Finset.mem_Ico.mp (support_windowFinsupp_subset hnm hj)).1
  · intro j hj
    have := (Finset.mem_Ico.mp (support_windowFinsupp_subset hnm hj)).2
    omega
  · exact hnm
  · exact hn.1
  · exact (representationCost_windowFinsupp_le_tailNorm x.property hnm).trans_lt hn.2
  · exact hMε

theorem greedySectionAt_eq_of_isGreedyCutoff_of_le
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ} {x : Seq A} {n m : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hn : IsGreedyCutoff p A x.val ε n) (hm : IsGreedyCutoff p A x.val ε m)
    (hnm : n ≤ m) (hMε : M * ε < 1 / 8) :
    greedySectionAt p A hp0 hp x n = greedySectionAt p A hp0 hp x m := by
  apply Seq.ext
  funext i
  rw [greedySectionAt_apply_of_isGreedyCutoff hp0 hp hn,
    greedySectionAt_apply_of_isGreedyCutoff hp0 hp hm]
  have hExp := strictGreedyExpansion_add_window_of_isGreedyCutoff
    hp0 hp hM hratio hn hm hnm hMε
  have hcoord := congrArg (fun c : ℕ →₀ ℤ => c i) hExp
  simp only [Finsupp.add_apply] at hcoord
  by_cases hin : i < n
  · have him : i < m := hin.trans_le hnm
    have hw : windowFinsupp A x.val n m i = 0 := by simp [hin, him]
    simp only [hin, him, ite_true]
    rw [hcoord, hw, add_zero]
  · by_cases him : i < m
    · have hni : n ≤ i := by omega
      have hg : strictGreedyExpansion p hp0 hp (intPartialSum p x.val n) i = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro h
        have := support_strictGreedyExpansion_subset_range_of_isGreedyCutoff hp0 hp hn h
        simp only [Finset.mem_range] at this
        omega
      have hw : windowFinsupp A x.val n m i = x.val i := by simp [hin, him]
      simp only [hin, him, ite_false, ite_true]
      rw [hcoord, hg, hw, zero_add]
    · simp [hin, him]

theorem greedySectionAt_eq_of_isGreedyCutoff
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ} {x : Seq A} {n m : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hn : IsGreedyCutoff p A x.val ε n) (hm : IsGreedyCutoff p A x.val ε m)
    (hMε : M * ε < 1 / 8) :
    greedySectionAt p A hp0 hp x n = greedySectionAt p A hp0 hp x m := by
  rcases le_total n m with hnm | hmn
  · exact greedySectionAt_eq_of_isGreedyCutoff_of_le hp0 hp hM hratio hn hm hnm hMε
  · exact (greedySectionAt_eq_of_isGreedyCutoff_of_le hp0 hp hM hratio hm hn hmn hMε).symm

theorem greedySectionAt_sub_mem_relations
    (p : ℕ → ℤ) (A : PositiveWeights) (hp0 : p 0 = 1) (hp : StrictMono p)
    (x : Seq A) (n : ℕ) :
    greedySectionAt p A hp0 hp x n - x ∈ relations p A := by
  let g := strictGreedyExpansion p hp0 hp (intPartialSum p x.val n)
  let c := g - headFinsupp A x.val n
  refine ⟨c, ?_, ?_⟩
  · change ofFinsupp A (g - headFinsupp A x.val n) = greedySectionAt p A hp0 hp x n - x
    rw [ofFinsupp_sub, ofFinsupp_headFinsupp]
    dsimp [greedySectionAt, tailSeq, g]
    abel
  · dsimp [c, g]
    rw [General.weightedSum_sub, weightedSum_strictGreedyExpansion hp0 hp,
      weightedSum_headFinsupp, sub_self]

theorem quotient_greedySectionAt_eq
    (p : ℕ → ℤ) (A : PositiveWeights) (hp0 : p 0 = 1) (hp : StrictMono p)
    (x : Seq A) (n : ℕ) :
    (greedySectionAt p A hp0 hp x n : Seq A ⧸ relations p A) = (x : Seq A ⧸ relations p A) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact greedySectionAt_sub_mem_relations p A hp0 hp x n

noncomputable def greedyCutoff {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (x : Seq A) (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (exists_isGreedyCutoff hp0 hp hM hratio x.property hε)

theorem isGreedyCutoff_greedyCutoff {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (x : Seq A) (hε : 0 < ε) :
    IsGreedyCutoff p A x.val ε (greedyCutoff hp0 hp hM hratio x hε) := by
  classical
  exact Nat.find_spec (exists_isGreedyCutoff hp0 hp hM hratio x.property hε)

noncomputable def canonicalGreedySection {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (x : Seq A) (hε : 0 < ε) : Seq A :=
  greedySectionAt p A hp0 hp x (greedyCutoff hp0 hp hM hratio x hε)

theorem canonicalGreedySection_eq_greedySectionAt
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ} {x : Seq A} {n : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hn : IsGreedyCutoff p A x.val ε n) (hMε : M * ε < 1 / 8) :
    canonicalGreedySection hp0 hp hM hratio x hε = greedySectionAt p A hp0 hp x n := by
  apply greedySectionAt_eq_of_isGreedyCutoff hp0 hp hM hratio
    (isGreedyCutoff_greedyCutoff hp0 hp hM hratio x hε) hn hMε

theorem canonicalGreedySection_sub_mem_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (x : Seq A) (hε : 0 < ε) :
    canonicalGreedySection hp0 hp hM hratio x hε - x ∈ relations p A := by
  exact greedySectionAt_sub_mem_relations p A hp0 hp x _

theorem quotient_canonicalGreedySection
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (x : Seq A) (hε : 0 < ε) :
    (canonicalGreedySection hp0 hp hM hratio x hε : Seq A ⧸ relations p A) =
      (x : Seq A ⧸ relations p A) := by
  exact quotient_greedySectionAt_eq p A hp0 hp x _

theorem headSeq_add_ofFinsupp_of_support_lt {A : PositiveWeights} {x : Seq A}
    {c : ℕ →₀ ℤ} {n : ℕ} (hc : ∀ i ∈ c.support, i < n) :
    headSeq A (x + ofFinsupp A c).val n = headSeq A x.val n + ofFinsupp A c := by
  apply Seq.ext
  funext i
  by_cases hi : i < n
  · simp [headSeq, head, hi]
  · have hci : c i = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro h
      exact hi (hc i h)
    simp [headSeq, head, hi, hci]

theorem headFinsupp_add_ofFinsupp_of_support_lt {A : PositiveWeights} {x : Seq A}
    {c : ℕ →₀ ℤ} {n : ℕ} (hc : ∀ i ∈ c.support, i < n) :
    headFinsupp A (x + ofFinsupp A c).val n = headFinsupp A x.val n + c := by
  apply ofFinsupp_injective A
  rw [ofFinsupp_headFinsupp, ofFinsupp_add, ofFinsupp_headFinsupp]
  exact headSeq_add_ofFinsupp_of_support_lt hc

theorem intPartialSum_add_ofFinsupp_of_support_lt {p : ℕ → ℤ} {A : PositiveWeights}
    {x : Seq A} {c : ℕ →₀ ℤ} {n : ℕ} (hc : ∀ i ∈ c.support, i < n) :
    intPartialSum p (x + ofFinsupp A c).val n =
      intPartialSum p x.val n + General.weightedSum p c := by
  have hfin := headFinsupp_add_ofFinsupp_of_support_lt (A := A) (x := x) (c := c) (n := n) hc
  have h := congrArg (General.weightedSum p) hfin
  simpa only [General.weightedSum_add, weightedSum_headFinsupp] using h

theorem tailSeq_add_ofFinsupp_of_support_lt {A : PositiveWeights} {x : Seq A}
    {c : ℕ →₀ ℤ} {n : ℕ} (hc : ∀ i ∈ c.support, i < n) :
    tailSeq A (x + ofFinsupp A c) n = tailSeq A x n := by
  apply Seq.ext
  funext i
  by_cases hi : i < n
  · simp [hi]
  · have hci : c i = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro h
      exact hi (hc i h)
    simp [hi, hci]

theorem tailNorm_add_ofFinsupp_of_support_lt {A : PositiveWeights} {x : Seq A}
    {c : ℕ →₀ ℤ} {n : ℕ} (hc : ∀ i ∈ c.support, i < n) :
    tailNorm A (x + ofFinsupp A c).val n = tailNorm A x.val n := by
  unfold tailNorm
  apply tsum_congr
  intro i
  have hni : ¬i + n < n := by omega
  have hci : c (i + n) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hni (hc (i + n) h)
  simp [weightTerm, hci]

theorem isGreedyCutoff_add_ofFinsupp_of_support_lt
    {p : ℕ → ℤ} {A : PositiveWeights} {x : Seq A} {c : ℕ →₀ ℤ} {ε : ℝ} {n : ℕ}
    (hc : ∀ i ∈ c.support, i < n) (hzero : General.weightedSum p c = 0)
    (hn : IsGreedyCutoff p A x.val ε n) :
    IsGreedyCutoff p A (x + ofFinsupp A c).val ε n := by
  constructor
  · rw [intPartialSum_add_ofFinsupp_of_support_lt hc, hzero, add_zero]
    exact hn.1
  · rw [tailNorm_add_ofFinsupp_of_support_lt hc]
    exact hn.2

theorem greedySectionAt_add_ofFinsupp_of_support_lt
    {p : ℕ → ℤ} {A : PositiveWeights} {x : Seq A} {c : ℕ →₀ ℤ} {n : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p)
    (hc : ∀ i ∈ c.support, i < n) (hzero : General.weightedSum p c = 0) :
    greedySectionAt p A hp0 hp (x + ofFinsupp A c) n = greedySectionAt p A hp0 hp x n := by
  unfold greedySectionAt
  rw [intPartialSum_add_ofFinsupp_of_support_lt hc, hzero, add_zero,
    tailSeq_add_ofFinsupp_of_support_lt hc]

theorem canonicalGreedySection_add_ofFinsupp
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) (c : ℕ →₀ ℤ)
    (hzero : General.weightedSum p c = 0) :
    canonicalGreedySection hp0 hp hM hratio (x + ofFinsupp A c) hε =
      canonicalGreedySection hp0 hp hM hratio x hε := by
  obtain ⟨N, hN⟩ := c.support.exists_nat_subset_range
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_isGreedyCutoff hp0 hp hM hratio x.property hε)
  let n := max K N
  have hKn : K ≤ n := le_max_left _ _
  have hNn : N ≤ n := le_max_right _ _
  have hn := hK n hKn
  have hc : ∀ i ∈ c.support, i < n := by
    intro i hi
    exact (Finset.mem_range.mp (hN hi)).trans_le hNn
  have hcut := isGreedyCutoff_add_ofFinsupp_of_support_lt hc hzero hn
  have hcanX := canonicalGreedySection_eq_greedySectionAt hp0 hp hM hratio hε hn hMε
  have hcanY := canonicalGreedySection_eq_greedySectionAt (x := x + ofFinsupp A c)
    hp0 hp hM hratio hε hcut hMε
  rw [hcanY, hcanX, greedySectionAt_add_ofFinsupp_of_support_lt hp0 hp hc hzero]

theorem canonicalGreedySection_eq_of_sub_mem_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ} {x y : Seq A}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8)
    (h : y - x ∈ relations p A) :
    canonicalGreedySection hp0 hp hM hratio y hε =
      canonicalGreedySection hp0 hp hM hratio x hε := by
  rcases h with ⟨c, hc, hzero⟩
  have hy : y = x + ofFinsupp A c := by
    calc
      y = x + (y - x) := by abel
      _ = x + ofFinsupp A c := by rw [hc]
  rw [hy]
  exact canonicalGreedySection_add_ofFinsupp hp0 hp hM hratio hε hMε x c hzero

theorem exists_positive_headWeightBound (A : PositiveWeights) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, i < n → δ ≤ A.coeff i := by
  induction n with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | succ n ih =>
      obtain ⟨δ, hδ, hbound⟩ := ih
      refine ⟨min δ (A.coeff n), lt_min hδ (A.pos n), ?_⟩
      intro i hi
      rw [Nat.lt_succ_iff] at hi
      rcases eq_or_lt_of_le hi with rfl | hin
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound i hin)

theorem eq_of_dist_lt_headWeightBound {A : PositiveWeights} {x y : Seq A} {δ : ℝ} {i : ℕ}
    (hδ : δ ≤ A.coeff i) (h : dist y x < δ) : y.val i = x.val i := by
  by_contra hne
  have hsub : y.val i - x.val i ≠ 0 := sub_ne_zero.mpr hne
  have habsInt : 1 ≤ |y.val i - x.val i| := Int.one_le_abs hsub
  have habs : (1 : ℝ) ≤ |(y.val i : ℝ) - (x.val i : ℝ)| := by exact_mod_cast habsInt
  have hterm : A.coeff i ≤ weightTerm A (fun j => y.val j - x.val j) i := by
    unfold weightTerm
    rw [Int.cast_sub]
    have hmul := mul_le_mul_of_nonneg_left habs (A.pos i).le
    simpa using hmul
  have hle : weightTerm A (fun j => y.val j - x.val j) i ≤
      weightedNorm A (fun j => y.val j - x.val j) := by
    exact (summableWeighted_sub y.property x.property).le_tsum i
      (fun j _ => weightTerm_nonneg A (fun j => y.val j - x.val j) j)
  have hdist : A.coeff i ≤ dist y x := by
    change A.coeff i ≤ weightedNorm A (fun j => y.val j - x.val j)
    exact hterm.trans hle
  linarith

theorem headSeq_eq_of_dist_lt_headWeightBound {A : PositiveWeights} {x y : Seq A}
    {δ : ℝ} {n : ℕ} (hδ : ∀ i, i < n → δ ≤ A.coeff i) (h : dist y x < δ) :
    headSeq A y.val n = headSeq A x.val n := by
  apply Seq.ext
  funext i
  by_cases hi : i < n
  · have heq := eq_of_dist_lt_headWeightBound (hδ i hi) h
    simp [headSeq, head, hi, heq]
  · simp [headSeq, head, hi]

theorem intPartialSum_eq_of_headSeq_eq (p : ℕ → ℤ) {A : PositiveWeights} {x y : Seq A} {n : ℕ}
    (h : headSeq A y.val n = headSeq A x.val n) :
    intPartialSum p y.val n = intPartialSum p x.val n := by
  classical
  unfold intPartialSum
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  have hv := congrArg (fun z : Seq A => z.val i) h
  simp [headSeq, head, hin] at hv
  rw [hv]

theorem isGreedyCutoff_of_headSeq_eq_of_dist_lt
    {p : ℕ → ℤ} {A : PositiveWeights} {x y : Seq A} {ε : ℝ} {n : ℕ}
    (hn : IsGreedyCutoff p A x.val ε n)
    (hhead : headSeq A y.val n = headSeq A x.val n)
    (hdist : dist y x < ε - tailNorm A x.val n) :
    IsGreedyCutoff p A y.val ε n := by
  constructor
  · rw [intPartialSum_eq_of_headSeq_eq p hhead]
    exact hn.1
  · rw [← dist_headSeq A y.property n, hhead]
    have hdist' : dist x y < ε - tailNorm A x.val n := by rwa [dist_comm]
    calc
      dist (headSeq A x.val n) y ≤ dist (headSeq A x.val n) x + dist x y :=
        dist_triangle _ _ _
      _ = tailNorm A x.val n + dist x y := by rw [dist_headSeq A x.property n]
      _ < tailNorm A x.val n + (ε - tailNorm A x.val n) := by linarith
      _ = ε := by ring

theorem canonicalGreedySection_sub_locally_constant
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Seq A, dist y x < δ →
      canonicalGreedySection hp0 hp hM hratio y hε - y =
        canonicalGreedySection hp0 hp hM hratio x hε - x := by
  obtain ⟨n, hn⟩ := exists_isGreedyCutoff hp0 hp hM hratio x.property hε
  obtain ⟨δh, hδh, hbound⟩ := exists_positive_headWeightBound A n
  have htail : 0 < ε - tailNorm A x.val n := sub_pos.mpr hn.2
  let δ := min δh (ε - tailNorm A x.val n)
  refine ⟨δ, lt_min hδh htail, ?_⟩
  intro y hy
  have hyh : dist y x < δh := hy.trans_le (min_le_left _ _)
  have hytail : dist y x < ε - tailNorm A x.val n := hy.trans_le (min_le_right _ _)
  have hhead := headSeq_eq_of_dist_lt_headWeightBound hbound hyh
  have hcutY := isGreedyCutoff_of_headSeq_eq_of_dist_lt hn hhead hytail
  have hcanX := canonicalGreedySection_eq_greedySectionAt hp0 hp hM hratio hε hn hMε
  have hcanY := canonicalGreedySection_eq_greedySectionAt (x := y) hp0 hp hM hratio hε hcutY hMε
  rw [hcanY, hcanX]
  have hpartial := intPartialSum_eq_of_headSeq_eq p hhead
  dsimp [greedySectionAt, tailSeq]
  rw [hpartial, hhead]
  abel

theorem continuousAt_canonicalGreedySection_sub
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) :
    ContinuousAt (fun y => canonicalGreedySection hp0 hp hM hratio y hε - y) x := by
  obtain ⟨δ, hδ, hlocal⟩ := canonicalGreedySection_sub_locally_constant
    hp0 hp hM hratio hε hMε x
  rw [Metric.continuousAt_iff]
  intro η hη
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  rw [hlocal y hy]
  simpa using hη

theorem continuousAt_canonicalGreedySection
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) (x : Seq A) :
    ContinuousAt (fun y => canonicalGreedySection hp0 hp hM hratio y hε) x := by
  obtain ⟨δ, hδ, hlocal⟩ := canonicalGreedySection_sub_locally_constant
    hp0 hp hM hratio hε hMε x
  rw [Metric.continuousAt_iff]
  intro η hη
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro y hy
  have hyδ : dist y x < δ := hy.trans_le (min_le_left _ _)
  have hyη : dist y x < η := hy.trans_le (min_le_right _ _)
  have hstep := hlocal y hyδ
  have hΓ : canonicalGreedySection hp0 hp hM hratio y hε -
      canonicalGreedySection hp0 hp hM hratio x hε = y - x := by
    calc
      canonicalGreedySection hp0 hp hM hratio y hε -
          canonicalGreedySection hp0 hp hM hratio x hε =
          (y - x) + ((canonicalGreedySection hp0 hp hM hratio y hε - y) -
            (canonicalGreedySection hp0 hp hM hratio x hε - x)) := by abel
      _ = y - x := by rw [hstep]; simp
  rw [dist_eq_norm, hΓ]
  simpa only [dist_eq_norm] using hyη

theorem continuous_canonicalGreedySection_sub
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    Continuous (fun y => canonicalGreedySection hp0 hp hM hratio y hε - y) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousAt_canonicalGreedySection_sub hp0 hp hM hratio hε hMε x

theorem continuous_canonicalGreedySection
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    Continuous (fun y => canonicalGreedySection hp0 hp hM hratio y hε) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousAt_canonicalGreedySection hp0 hp hM hratio hε hMε x

#print axioms KiwiLean.S0689.Weighted.greedySectionAt_eq_of_isGreedyCutoff
#print axioms KiwiLean.S0689.Weighted.canonicalGreedySection_sub_mem_relations
#print axioms KiwiLean.S0689.Weighted.quotient_canonicalGreedySection
#print axioms KiwiLean.S0689.Weighted.canonicalGreedySection_eq_of_sub_mem_relations
#print axioms KiwiLean.S0689.Weighted.continuousAt_canonicalGreedySection_sub
#print axioms KiwiLean.S0689.Weighted.continuous_canonicalGreedySection

end

end KiwiLean.S0689.Weighted
