import KiwiLean.R398.DiameterGrid
import KiwiLean.R398.DiameterCylinder

/-! A successful grid cell is an upper cumulative event minus the union
of lower faces. Only coordinates whose lower grid index is positive can
enter that union. This avoids ever querying a polygon at zero threshold. -/

namespace KiwiLean.R398

open Set
open KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def cdf (n J : ℕ) (r : ℝ) (q : Dir n → ℕ) : Set Config :=
  {ω | ∀ i, gridCode n J r i ω < q i}

def positiveCoordinates {n J : ℕ} (k : Dir n → Fin J) : Finset (Dir n) :=
  Finset.univ.filter fun i => 0 < (k i:ℕ)

def cellCut {n J : ℕ} (k : Dir n → Fin J) (S : Finset (Dir n)) (i : Dir n) : ℕ :=
  if i ∈ S then (k i:ℕ) else (k i:ℕ)+1

theorem positiveCoordinates_nonempty {n J : ℕ} {k : Dir n → Fin J} (hk : successful k) :
    (positiveCoordinates k).Nonempty := by
  obtain ⟨i,hi⟩ := hk
  have hb := (k (opposite n i)).isLt
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩

theorem cellCut_pos {n J : ℕ} (k : Dir n → Fin J) {S : Finset (Dir n)}
    (hS : S ⊆ positiveCoordinates k) (i : Dir n) : 0 < cellCut k S i := by
  unfold cellCut
  split_ifs with h
  · exact (Finset.mem_filter.mp (hS h)).2
  · exact Nat.zero_lt_succ _

theorem cellCut_le {n J : ℕ} (k : Dir n → Fin J) (S : Finset (Dir n)) (i : Dir n) :
    cellCut k S i ≤ J := by
  have := (k i).isLt
  unfold cellCut
  split_ifs <;> omega

theorem cdf_eq_compl {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) {q : Dir n → ℕ}
    (hq : ∀ i, 0 < q i) (hJq : ∀ i, q i ≤ J) :
    cdf n J r q = (polygonHit n (fun i => threshold r J (q i)))ᶜ := by
  ext ω
  simp only [cdf,mem_ofPred_eq,mem_compl_iff,polygonHit,mem_iUnion,not_exists]
  exact forall_congr' fun i => by rw [← le_gridCode_iff hr i ω (hq i) (hJq i),not_le]

theorem measurableSet_cdf_cut {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) {k : Dir n → Fin J}
    {S : Finset (Dir n)} (hS : S ⊆ positiveCoordinates k) :
    MeasurableSet (cdf n J r (cellCut k S)) := by
  rw [cdf_eq_compl hr (cellCut_pos k hS) (cellCut_le k S)]
  exact (measurableSet_polygonHit n _).compl

theorem iInter_cdf_singleton {n J : ℕ} (r : ℝ) (k : Dir n → Fin J)
    {S : Finset (Dir n)} (hS : S.Nonempty) :
    (⋂ i ∈ S, cdf n J r (cellCut k {i})) = cdf n J r (cellCut k S) := by
  ext ω
  simp only [mem_iInter,cdf,mem_ofPred_eq]
  constructor
  · intro h j
    by_cases hj : j ∈ S
    · simpa only [cellCut,hj,Finset.mem_singleton_self,ite_true] using h j hj j
    · obtain ⟨i,hi⟩ := hS
      have hne : j ≠ i := fun e => hj (e ▸ hi)
      simpa only [cellCut,Finset.mem_singleton,hne,hj,ite_false] using h i hi j
  · intro h i hi j
    by_cases e : j = i
    · subst j
      simpa only [cellCut,hi,Finset.mem_singleton_self,ite_true] using h i
    · by_cases hj : j ∈ S
      · have hb := h j
        simp only [cellCut,hj,ite_true] at hb
        simpa only [cellCut,Finset.mem_singleton,e,ite_false] using (Nat.lt_succ_of_lt hb)
      · simpa only [cellCut,Finset.mem_singleton,e,hj,ite_false] using h j

theorem cdf_subsets_empty {n J : ℕ} (r : ℝ) (k : Dir n → Fin J) (S : Finset (Dir n)) :
    cdf n J r (cellCut k S) ⊆ cdf n J r (cellCut k ∅) := by
  intro ω h i
  have hh := h i
  change gridCode n J r i ω < cellCut k S i at hh
  change gridCode n J r i ω < cellCut k ∅ i
  unfold cellCut at *
  simp only [Finset.notMem_empty,ite_false]
  split_ifs at hh <;> omega

theorem gridCell_eq_cdf_sdiff {n J : ℕ} (r : ℝ) (k : Dir n → Fin J) :
    gridCell n J r k = cdf n J r (cellCut k ∅) \
      (⋃ i ∈ positiveCoordinates k, cdf n J r (cellCut k {i})) := by
  ext ω
  simp only [gridCell,cdf,mem_ofPred_eq,mem_sdiff,mem_iUnion,not_exists,cellCut,
    Finset.notMem_empty,ite_false,Finset.mem_singleton,positiveCoordinates,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact ⟨fun i => by rw [h i]; omega,fun i _ hbad => by simpa [h i] using hbad i⟩
  · rintro ⟨hupper,hlower⟩ i
    have hu := hupper i
    have hh : ¬gridCode n J r i ω < (k i:ℕ) := by
      intro hbad
      apply hlower i (by omega)
      intro j
      by_cases hj : j = i
      · simpa only [hj,ite_true] using hbad
      · simpa only [hj,ite_false] using hupper j
    omega

theorem measurableSet_gridCell {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) (k : Dir n → Fin J) :
    MeasurableSet (gridCell n J r k) := by
  rw [gridCell_eq_cdf_sdiff]
  exact (measurableSet_cdf_cut hr (Finset.empty_subset _)).diff
    ((positiveCoordinates k).measurableSet_biUnion fun _ hi =>
      measurableSet_cdf_cut hr (Finset.singleton_subset_iff.mpr hi))

theorem disjoint_gridCell {n J : ℕ} (r : ℝ) :
    Pairwise (Function.onFun Disjoint (gridCell n J r)) := by
  intro k k' hkk
  rw [Function.onFun,Set.disjoint_left]
  intro ω h h'
  apply hkk
  funext i
  exact Fin.ext ((h i).symm.trans (h' i))

theorem disjoint_outsideGrid_gridCell {n J : ℕ} (r : ℝ) (k : Dir n → Fin J) :
    Disjoint (outsideGrid n J r) (gridCell n J r k) := by
  rw [Set.disjoint_left]
  intro ω h h'
  obtain ⟨i,hi⟩ := h
  exact (k i).isLt.ne ((h' i).symm.trans hi)

theorem measurableSet_gridEvent {n J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet (gridEvent n J r) := by
  rw [gridEvent_eq_outside_union_cells,outsideGrid_eq hJ hr]
  exact (measurableSet_polygonHit n _).union
    (MeasurableSet.iUnion fun k => measurableSet_gridCell hr k.val)

theorem gridEvent_agrees {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) {r : ℝ} (hr : 0 ≤ r)
    {ω ν : Config} (agree : ∀ x ∈ closedDisk (r/shrink n+1), ω x = ν x) :
    ω ∈ gridEvent n J r ↔ ν ∈ gridEvent n J r := by
  have cutAgree (k : Dir n → Fin J) (S : Finset (Dir n)) (hS : S ⊆ positiveCoordinates k) :
      ω ∈ cdf n J r (cellCut k S) ↔ ν ∈ cdf n J r (cellCut k S) := by
    rw [cdf_eq_compl hr (cellCut_pos k hS) (cellCut_le k S)]
    simp only [mem_compl_iff]
    apply not_congr (polygonHit_agrees hn hr (fun i => ?_) agree)
    exact (threshold_mono hr J (cellCut_le k S i)).trans_eq (threshold_top hJ r)
  have cellAgree (k : Dir n → Fin J) : ω ∈ gridCell n J r k ↔ ν ∈ gridCell n J r k := by
    rw [gridCell_eq_cdf_sdiff]
    simp only [mem_sdiff,mem_iUnion,cutAgree k ∅ (Finset.empty_subset _)]
    apply and_congr_right'
    apply not_congr
    apply exists_congr
    intro i
    apply exists_congr
    intro hi
    exact cutAgree k {i} (Finset.singleton_subset_iff.mpr hi)
  rw [gridEvent_eq_outside_union_cells,outsideGrid_eq hJ hr]
  simp only [mem_union,mem_iUnion]
  exact or_congr (polygonHit_agrees hn hr (fun _ => le_rfl) agree)
    (exists_congr fun k => cellAgree k.val)

end
end KiwiLean.R398
