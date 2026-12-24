import KiwiLean.R398.GridCells
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact linear reconstruction of the grid probability from positive
threshold polygon cuts, followed by its finite error amplification. -/

namespace KiwiLean.R398

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def nonemptySubsets {α : Type*} (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter Finset.Nonempty

private theorem signs_sum (μ : Measure Config) [IsProbabilityMeasure μ]
    {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    (∑ T ∈ nonemptySubsets s, (-1 : ℝ)^(T.card+1)) = 1 := by
  have he : (⋃ i ∈ s, (univ : Set Config)) = univ := by
    obtain ⟨i,hi⟩ := hs
    exact Subset.antisymm (subset_univ _) (subset_iUnion_of_subset i
      (subset_iUnion_of_subset hi Subset.rfl))
  have hm := measureReal_biUnion_eq_sum_powerset (μ := μ) (t := s) (s := fun _ => (univ : Set Config))
    (fun _ _ => MeasurableSet.univ)
  have hμ : μ.real univ = 1 := by simp
  simpa only [he,iInter_univ,hμ,mul_one,nonemptySubsets] using hm.symm

def cellDifference {n J : ℕ} (k : Dir n → Fin J) (H : (Dir n → ℕ) → ℝ) : ℝ :=
  H (cellCut k ∅) -
    ∑ S ∈ nonemptySubsets (positiveCoordinates k), (-1:ℝ)^(S.card+1) * H (cellCut k S)

def scaledHits (μ : Measure Config) (n J : ℕ) (r L : ℝ) (q : Dir n → ℕ) : ℝ :=
  L * μ.real (polygonHit n (fun i => threshold r J (q i)))

abbrev GoodCell (n J : ℕ) := {k : Dir n → Fin J // successful k}

def gridLinear (n J : ℕ) (H : (Dir n → ℕ) → ℝ) : ℝ :=
  H (fun _ => J) - ∑ k : GoodCell n J, cellDifference k.val H

def gridCoefficient {n : ℕ} (J : ℕ) (p : (Dir n → ℝ) → ℝ) : ℝ :=
  gridLinear n J (fun q => p (fun i => (q i:ℝ) / J))

theorem measureReal_gridCell (μ : Measure Config) [IsProbabilityMeasure μ]
    {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) {k : Dir n → Fin J} (hk : successful k) (L : ℝ) :
    L * μ.real (gridCell n J r k) = -cellDifference k (scaledHits μ n J r L) := by
  let s := positiveCoordinates k
  let A := fun i : Dir n => cdf n J r (cellCut k {i})
  have hm : ∀ i ∈ s, MeasurableSet (A i) := fun _ hi =>
    measurableSet_cdf_cut hr (Finset.singleton_subset_iff.mpr hi)
  have hsub : (⋃ i ∈ s, A i) ⊆ cdf n J r (cellCut k ∅) :=
    iUnion₂_subset fun _ _ => cdf_subsets_empty r k _
  have hie : μ.real (⋃ i ∈ s, A i) =
      ∑ S ∈ nonemptySubsets s, (-1:ℝ)^(S.card+1) * μ.real (cdf n J r (cellCut k S)) := by
    rw [measureReal_biUnion_eq_sum_powerset hm]
    apply Finset.sum_congr rfl
    intro S hS
    rw [show (⋂ i ∈ S, A i) = cdf n J r (cellCut k S) from
      iInter_cdf_singleton r k (Finset.mem_filter.mp hS).2]
  have hμ : μ.real univ = 1 := by simp
  have hcomp (S : Finset (Dir n)) (hS : S ⊆ s) :
      L * μ.real (cdf n J r (cellCut k S)) = L - scaledHits μ n J r L (cellCut k S) := by
    rw [cdf_eq_compl hr (cellCut_pos k hS) (cellCut_le k S),measureReal_compl
      (measurableSet_polygonHit n _),hμ,mul_sub,mul_one,scaledHits]
  change L * μ.real (gridCell n J r k) =
    -(scaledHits μ n J r L (cellCut k ∅) -
      ∑ S ∈ nonemptySubsets s, (-1:ℝ)^(S.card+1)*scaledHits μ n J r L (cellCut k S))
  rw [gridCell_eq_cdf_sdiff,measureReal_sdiff hsub (s.measurableSet_biUnion hm),mul_sub,
    hcomp ∅ (Finset.empty_subset _),hie,Finset.mul_sum]
  have he : (∑ S ∈ nonemptySubsets s, L * ((-1:ℝ)^(S.card+1) * μ.real (cdf n J r (cellCut k S)))) =
      (∑ S ∈ nonemptySubsets s, (-1:ℝ)^(S.card+1) * (L - scaledHits μ n J r L (cellCut k S))) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [mul_left_comm,hcomp S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  rw [he]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,signs_sum μ (positiveCoordinates_nonempty hk),one_mul]
  ring

theorem measureReal_gridEvent (μ : Measure Config) [IsProbabilityMeasure μ]
    {n J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 ≤ r) (L : ℝ) :
    L * μ.real (gridEvent n J r) = gridLinear n J (scaledHits μ n J r L) := by
  let B := fun k : GoodCell n J => gridCell n J r k.val
  have hd : Disjoint (outsideGrid n J r) (⋃ k, B k) := by
    rw [Set.disjoint_left]
    intro ω h h'
    obtain ⟨k,hk⟩ := mem_iUnion.mp h'
    exact (Set.disjoint_left.mp (disjoint_outsideGrid_gridCell r k.val)) h hk
  have hB : ∀ k, MeasurableSet (B k) := fun _ => measurableSet_gridCell hr _
  have hb : Pairwise (Function.onFun Disjoint B) :=
    fun k l hkl => disjoint_gridCell r (fun h => hkl (Subtype.ext h))
  rw [gridEvent_eq_outside_union_cells,measureReal_union hd (MeasurableSet.iUnion hB),
    measureReal_iUnion_fintype hb hB,outsideGrid_eq hJ hr,mul_add,Finset.mul_sum,gridLinear]
  have he : (∑ k : GoodCell n J, L * μ.real (B k)) =
      -(∑ k : GoodCell n J, cellDifference k.val (scaledHits μ n J r L)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact measureReal_gridCell μ hr k.property L
  rw [he,← sub_eq_add_neg]
  congr 1
  unfold scaledHits
  simp only [threshold_top hJ]

private theorem subsetCount {n J : ℕ} (k : Dir n → Fin J) :
    (nonemptySubsets (positiveCoordinates k)).card + 1 ≤ 2^(2*n) := by
  let s := positiveCoordinates k
  have hss : nonemptySubsets s ⊂ s.powerset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hh : ∅ ∈ nonemptySubsets s := he ▸ Finset.empty_mem_powerset s
    exact Finset.not_nonempty_empty (Finset.mem_filter.mp hh).2
  calc
    _ ≤ s.powerset.card := Finset.card_lt_card hss
    _ = 2^s.card := Finset.card_powerset _
    _ ≤ _ := by
      have hh := Finset.card_le_univ s
      simp only [Fintype.card_fin] at hh
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hh

private theorem cellDifference_error {n J : ℕ} (k : Dir n → Fin J)
    {H P : (Dir n → ℕ) → ℝ} {e : ℝ} (he : 0 ≤ e)
    (bound : ∀ q : Dir n → ℕ, (∀ i, 0 < q i) → (∀ i, q i ≤ J) → |H q-P q| ≤ e) :
    |cellDifference k H-cellDifference k P| ≤ (2:ℝ)^(2*n)*e := by
  let S := nonemptySubsets (positiveCoordinates k)
  have hd : cellDifference k H-cellDifference k P =
      (H (cellCut k ∅)-P (cellCut k ∅)) -
        ∑ T ∈ S, (-1:ℝ)^(T.card+1)*(H (cellCut k T)-P (cellCut k T)) := by
    simp only [cellDifference,S,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hd]
  have hb := bound (cellCut k ∅) (cellCut_pos k (Finset.empty_subset _)) (cellCut_le k _)
  have hs : |∑ T ∈ S, (-1:ℝ)^(T.card+1)*(H (cellCut k T)-P (cellCut k T))| ≤ S.card*e := by
    calc
      _ ≤ ∑ T ∈ S, |(-1:ℝ)^(T.card+1)*(H (cellCut k T)-P (cellCut k T))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S, e := by
        apply Finset.sum_le_sum
        intro T hT
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact bound (cellCut k T) (cellCut_pos k (Finset.mem_powerset.mp
          (Finset.mem_filter.mp hT).1)) (cellCut_le k _)
      _ = _ := by simp
  calc
    _ ≤ |H (cellCut k ∅)-P (cellCut k ∅)| +
        |∑ T ∈ S, (-1:ℝ)^(T.card+1)*(H (cellCut k T)-P (cellCut k T))| := abs_sub _ _
    _ ≤ ((S.card:ℝ)+1)*e := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast subsetCount k) he

theorem gridLinear_error {n J : ℕ} (hJ : 0 < J) {H P : (Dir n → ℕ) → ℝ} {e : ℝ}
    (he : 0 ≤ e)
    (bound : ∀ q : Dir n → ℕ, (∀ i, 0 < q i) → (∀ i, q i ≤ J) → |H q-P q| ≤ e) :
    |gridLinear n J H-gridLinear n J P| ≤ (1+(2*(J:ℝ))^(2*n))*e := by
  have hd : gridLinear n J H-gridLinear n J P =
      (H (fun _ => J)-P (fun _ => J)) -
        ∑ k : GoodCell n J, (cellDifference k.val H-cellDifference k.val P) := by
    simp only [gridLinear,Finset.sum_sub_distrib]
    ring
  rw [hd]
  have hs : |∑ k : GoodCell n J, (cellDifference k.val H-cellDifference k.val P)| ≤
      ((2*(J:ℝ))^(2*n))*e := by
    calc
      _ ≤ ∑ k : GoodCell n J, |cellDifference k.val H-cellDifference k.val P| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : GoodCell n J, (2:ℝ)^(2*n)*e := by
        exact Finset.sum_le_sum fun k _ => cellDifference_error k.val he bound
      _ = (Fintype.card (GoodCell n J):ℝ)*((2:ℝ)^(2*n)*e) := by simp
      _ ≤ ((J:ℝ)^(2*n))*((2:ℝ)^(2*n)*e) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : Fintype.card (GoodCell n J) ≤ J^(2*n) := by
          calc
            _ ≤ Fintype.card (Dir n → Fin J) := Fintype.card_le_of_injective _ Subtype.val_injective
            _ = _ := by simp [Fintype.card_pi]
        exact_mod_cast hcard
      _ = _ := by rw [mul_pow]; ring
  have ht := bound (fun _ => J) (fun _ => hJ) (fun _ => le_rfl)
  calc
    _ ≤ |H (fun _ => J)-P (fun _ => J)| +
        |∑ k : GoodCell n J, (cellDifference k.val H-cellDifference k.val P)| := abs_sub _ _
    _ ≤ _ := by linarith

end
end KiwiLean.R398
