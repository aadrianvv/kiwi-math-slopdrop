
import KiwiLean.R404.Dec26OrdinaryCoupleRemainder
import Mathlib.MeasureTheory.Measure.Restrict

/-! Match exactly the smaller mass in each cell of a finite table and
complete the two leftover marginals. The coupling exists even for
zero-mass cells, nonexhaustive windows and changing cell weights. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open Set MeasureTheory
open scoped ENNReal Function

variable {E : Type*} [MeasurableSpace E]
def piece (μ : Measure E) (C : Set E) (m : ℝ≥0∞) := (m / μ C) • μ.restrict C

theorem piece_below (μ : Measure E) (C : Set E) {m : ℝ≥0∞} (h : m ≤ μ C) :
    piece μ C m ≤ μ.restrict C := by
  have frac : m / μ C ≤ 1 := (ENNReal.div_le_of_le_mul (by simpa only [one_mul] using h))
  intro B
  rw [piece,Measure.smul_apply,smul_eq_mul]
  calc (m / μ C) * μ.restrict C B ≤ 1 * μ.restrict C B := by gcongr
       _ = _ := one_mul _

theorem piece_total (μ : Measure E) [IsFiniteMeasure μ] (C : Set E) {m : ℝ≥0∞} (h : m ≤ μ C) :
    piece μ C m univ = m := by
  rw [piece,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.div_mul_cancel' (fun z => bot_unique (h.trans_eq z)) (fun z => (measure_ne_top μ _ z).elim)

theorem same_cell (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set E)
    (mc : MeasurableSet C) :
    ∃ t : Measure (E × E), t.fst ≤ μ.restrict C ∧ t.snd ≤ ν.restrict C ∧
      t univ = min (μ C) (ν C) ∧ ∀ᵐ z ∂t, z.1 ∈ C ∧ z.2 ∈ C := by
  let m := min (μ C) (ν C)
  have l : m ≤ μ C := min_le_left _ _
  have r : m ≤ ν C := min_le_right _ _
  let a := piece μ C m
  let b := piece ν C m
  let : IsFiniteMeasure a := isFiniteMeasure_of_le _ (piece_below μ C l)
  let : IsFiniteMeasure b := isFiniteMeasure_of_le _ (piece_below ν C r)
  have t1 : a univ = m := piece_total μ C l
  obtain ⟨t,ta,tb⟩ := equal_remainders a b (t1.trans (piece_total ν C r).symm)
  have left : t.fst ≤ μ.restrict C := ta ▸ piece_below μ C l
  have right : t.snd ≤ ν.restrict C := tb ▸ piece_below ν C r
  have a1 : ∀ᵐ z ∂t.fst, z ∈ C := (ae_restrict_mem mc).filter_mono (ae_mono left)
  have a2 : ∀ᵐ z ∂t.snd, z ∈ C := (ae_restrict_mem mc).filter_mono (ae_mono right)
  exact ⟨t,left,right,(Measure.fst_univ.symm.trans ((congrArg (fun q : Measure E => q univ) ta).trans t1)),
    ((ae_map_iff measurable_fst.aemeasurable mc).mp a1).and ((ae_map_iff measurable_snd.aemeasurable mc).mp a2)⟩

theorem match_cells {ι : Type*} [Fintype ι] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : ι → Set E) (mc : ∀ i, MeasurableSet (C i)) (disj : Pairwise (Disjoint on C))
    (G : Set (E × E)) (good : ∀ i, C i ×ˢ C i ⊆ G) :
    ∃ t : Measure (E × E), t.fst = μ ∧ t.snd = ν ∧ IsProbabilityMeasure t ∧
      ∑ i, min (μ (C i)) (ν (C i)) ≤ t G := by
  choose q ql qr qt support using fun i => same_cell μ ν (C i) (mc i)
  let s := Measure.sum q
  have combine (v : Measure E) (M : ι → Measure E) (small : ∀ i, M i ≤ v.restrict (C i)) :
      Measure.sum M ≤ v := by
    refine le_trans ?_ (Measure.restrict_le_self (μ:=v) (s:=⋃ i, C i))
    rw [Measure.restrict_iUnion disj mc]
    apply Measure.le_iff.mpr
    intro B mb
    simp only [Measure.sum_apply _ mb]
    exact ENNReal.tsum_le_tsum fun i => small i B
  have l : s.fst ≤ μ := by rw [Measure.fst_sum]; exact combine _ _ ql
  have r : s.snd ≤ ν := by rw [Measure.snd_sum]; exact combine _ _ qr
  let : IsFiniteMeasure s := ⟨(Measure.fst_univ (ρ:=s)) ▸ (l univ).trans_lt (measure_lt_top μ univ)⟩
  obtain ⟨t,tl,tr,sub,pr⟩ := complete_subcoupling μ ν s l r
  have agree (i : ι) : q i G = q i univ := measure_congr (by
    filter_upwards [support i] with z hz
    exact propext ⟨fun _ => trivial,fun _ => good i hz⟩)
  have cost : s G = ∑ i, min (μ (C i)) (ν (C i)) := by
    simp only [s,Measure.sum_apply_of_countable,tsum_fintype,agree,qt]
  exact ⟨t,tl,tr,pr,cost ▸ sub G⟩

#print axioms match_cells
end KiwiLean.R404.OrdinaryCouple
end


