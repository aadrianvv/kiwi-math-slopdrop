import KiwiLean.S0003.HeatPotential

/-! First entrance at finitely many deterministic times. This
avoids a stopping-time assertion in the occupation estimate.
At each first entrance, a deterministic-time Markov lower bound
charges a short future window. These charges can be added because
the first-entrance events are disjoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

variable {Ω : Type*}

def early (D : ℝ → Set Ω) (s : Finset ℝ) (q : ℝ) :=
  D q \ (⋃ p ∈ s.filter (· < q), D p)

lemma early_disjoint (D : ℝ → Set Ω) (s : Finset ℝ) :
    Set.PairwiseDisjoint (↑s) (early D s) := by
  intro p hp q hq pq
  apply Set.disjoint_left.mpr
  intro ω P Q
  rcases lt_or_gt_of_ne pq with l|l
  · exact Q.2 (mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,l⟩, P.1⟩)
  exact P.2 (mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hq,l⟩, Q.1⟩)

lemma early_union (D : ℝ → Set Ω) (s : Finset ℝ) :
    (⋃ q ∈ s, early D s q) = ⋃ q ∈ s, D q := by
  classical
  refine Subset.antisymm (iUnion₂_mono fun _ _ => sdiff_subset) ?_
  intro ω h
  let v := s.filter fun t => ω ∈ D t
  obtain ⟨q,hq,E⟩ := mem_iUnion₂.mp h
  have B : v.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨hq,E⟩⟩
  obtain ⟨hq',E'⟩ := Finset.mem_filter.mp (v.min'_mem B)
  refine mem_iUnion₂.mpr ⟨_,hq',E',?_⟩
  intro e
  obtain ⟨p,hp,U⟩ := mem_iUnion₂.mp e
  obtain ⟨P,L⟩ := Finset.mem_filter.mp hp
  exact L.not_ge (v.min'_le p (Finset.mem_filter.mpr ⟨P,U⟩))

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {D Y : ℝ → Set Ω} {δ : ℝ}

theorem finite_occupation (δp : 0 < δ) (δl : δ ≤ 1) (s : Finset ℝ)
    (win : ∀ q ∈ s, q ∈ Icc (0:ℝ) 1) (md : ∀ q, MeasurableSet (D q))
    (my : ∀ t, MeasurableSet (Y t))
    (stay : ∀ q ∈ s, ∀ t ∈ Ioc q (q+δ),
      μ.real (early D s q) / 2 ≤ μ.real (early D s q ∩ Y t))
    {A p b : ℝ} (an : 0 ≤ A) (hp : 0 < p) (hb : 0 < b)
    (heat : ∀ t ∈ Ioc (0:ℝ) 2, μ.real (Y t) ≤ A * gaussian p b t) :
    δ * (μ.real (⋃ q ∈ s, D q) / 2) ≤ A * (b ^ (-p) * Gamma p) := by
  let E := early D s
  have m (q : ℝ) : MeasurableSet (E q) :=
    (md q).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ => md p)
  let f (q : ℝ) := (Ioc q (q+δ)).indicator fun _ => μ.real (E q) / 2
  have I (q : ℝ) : IntegrableOn (f q) (Ioc (0:ℝ) 2) :=
    (integrable_const _).indicator measurableSet_Ioc
  have B (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 2) :
      ∑ q ∈ s, f q t ≤ A * gaussian p b t := by
    refine le_trans (b := ∑ q ∈ s, μ.real (E q ∩ Y t)) (Finset.sum_le_sum ?_) ?_
    · intro q hq
      by_cases Z : t ∈ Ioc q (q+δ)
      · rw [show f q t = _ from indicator_of_mem Z _]
        exact stay q hq t Z
      rw [show f q t = 0 from indicator_of_notMem Z _]
      exact measureReal_nonneg
    have H : Set.PairwiseDisjoint (↑s) (fun q => E q ∩ Y t) := by
      intro q hq u hu ne
      exact Disjoint.mono inter_subset_left inter_subset_left (early_disjoint D s hq hu ne)
    rw [← measureReal_biUnion_finset H (fun q _ => (m q).inter (my t))]
    exact (measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)).trans (heat t ht)
  have R := gaussian_occupation hp hb an (f := fun t => ∑ q ∈ s, f q t)
    (integrable_finsetSum s (fun q _ => I q)) B
  rw [integral_finsetSum s (fun q _ => I q)] at R
  rw [← early_union D s,measureReal_biUnion_finset (early_disjoint D s) (fun q _ => m q),
    Finset.sum_div,Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) R
  intro q hq
  have sub : Ioc q (q+δ) ⊆ Ioc (0:ℝ) 2 :=
    Ioc_subset_Ioc (win q hq).1 (by linarith [(win q hq).2])
  unfold f
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub,setIntegral_const,
    Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left δp.le,smul_eq_mul]

end Rayleigh
end KiwiLean.S0003
