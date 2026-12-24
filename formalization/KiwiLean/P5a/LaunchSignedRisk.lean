import KiwiLean.P5a.LaunchBudget
import KiwiLean.P5a.LaunchAncestry

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical Function

variable {u : ℕ} {τ : ℝ} {F : Set Proposal} {w : ℕ → Bool}

def depart (R : ℝ) (N u : ℕ) (w : ℕ → Bool) (j : ℕ) :=
  matched R N w j ∩ {ω | boundary (path R N j ω) (u+1)}

def loss (R : ℝ) (N u : ℕ) (w : ℕ → Bool) (F : Set Proposal) :=
  spells R N w ∩ {ω | ∃ i : ℕ, straddles R N u i ω ∧ proposal i ω ∈ F}

theorem depart_early (R : ℝ) (N u : ℕ) (w : ℕ → Bool) (j : ℕ) :
    Early j (depart R N u w j) := by
  have hs := path_meas R N j
  have hb : MeasurableSet {ω | boundary (path R N j ω) (u+1)} :=
    (measurable_live hs.snd.fst).compl.inter (measurableSet_eq_fun hs.snd.snd measurable_const)
  refine ⟨(measurable_matched R N w j).inter hb,?_⟩
  intro x y he
  simp only [depart,mem_inter_iff,mem_ofPred_eq,matched_prefix R N w j x y he,
    path_prefix R N j x y he]

theorem depart_unique (hi : ω ∈ depart R N u w i) (hj : ω ∈ depart R N u w j) : i = j := by
  let d := max (min (path R N i ω).1.1 (path R N i ω).1.2)
    (min (path R N j ω).1.1 (path R N j ω).1.2)
  exact start_unique (d := d) (R := R) (N := N) (k := u) (w := w) (ω := ω)
    ⟨hi.1,hi.2,fun _ => le_max_left _ _⟩ ⟨hj.1,hj.2,fun _ => le_max_right _ _⟩

theorem leap_signed (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N u : ℕ) (w : ℕ → Bool)
    (hE : Early i E) (hF : MeasurableSet F) :
    (source π).real (leaps E F R N u i ∩ spells R N w) ≤
      (1/2:ℝ)^u * (source π).real (leaps E F R N u i) := by
  have he := leaps_early hE hF R N u
  rw [conditional_word hp hr N w he]
  have hi : Integrable (bet R N w (i+1)) (source π) :=
    (integrable_const 1).mono' (measurable_bet R N w (i+1)).aestronglyMeasurable
      (ae_of_all _ (bet_bound R N w (i+1)))
  refine (gated_integral he.1 hi (a := 0) ?_).2
  intro ω h
  have hb := leaps_boundary h
  by_cases hm : ω ∈ matched R N w (i+1) <;>
    simp [bet,stake,hm,forecast,hb.1,hb.2]

theorem full_union (ν : Measure Tape) [IsProbabilityMeasure ν]
    (S : ℕ → Set Tape) {c : ℝ} (h : ∀ H : ℕ, (∑ q ∈ Finset.range H, ν.real (S q)) ≤ c) :
    ν.real (⋃ q, S q) ≤ c := by
  let A (H : ℕ) := ⋃ q ∈ Finset.range H, S q
  have hm : Monotone A := fun _ _ he => iUnion₂_mono' fun q hq =>
    ⟨q,Finset.range_mono he hq,Subset.rfl⟩
  have hu : (⋃ q, S q) ⊆ ⋃ H, A H := by
    refine iUnion_subset fun q => subset_iUnion_of_subset (q+1) ?_
    exact subset_iUnion₂_of_subset q (Finset.mem_range.mpr (Nat.lt_succ_self _)) Subset.rfl
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
    (tendsto_measure_iUnion_atTop (μ := ν) hm)
  refine (measureReal_mono hu).trans (le_of_tendsto ht (Eventually.of_forall fun H => ?_))
  exact (measureReal_biUnion_finset_le _ S).trans (h H)

theorem depart_loss (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (N u : ℕ) (w : ℕ → Bool)
    (hF : MeasurableSet F) (j : ℕ) :
    (source π).real (⋃ q, leaps (depart R N u w j) F R N u (j+q) ∩ spells R N w) ≤
      (16 * stripCost π τ * risk π R F) *
        (source π).real (depart R N u w j ∩ spells R N w) := by
  have hr' : 0 < R := by linarith
  have he := depart_early R N u w j
  rw [boundary_mass hp hr' w he (N := N) (k := u) (fun _ hw => hw)]
  apply full_union
  intro H
  refine (Finset.sum_le_sum (s := Finset.range H) (fun q _ =>
    leap_signed hp hr' N u w (early_later he (Nat.le_add_right j q)) hF)).trans ?_
  rw [← Finset.mul_sum]
  have hc : ∀ ω ∈ depart R N u w j, remain (path R N j ω) ≤ u+1 :=
    fun _ hw => (boundary_data (R := R) hw.2).1.le
  refine (mul_le_mul_of_nonneg_left (leaps_sum hr hp hτ hπ he hc hF H)
    (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

/-- After an arbitrary matching word the cost of a possible ancestor
is bounded uniformly in its index u and the total skeleton length. -/
theorem signed_loss (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hu : u < N) (w : ℕ → Bool)
    (hF : MeasurableSet F) :
    (source π).real (loss R N u w F) ≤
      (16 * stripCost π τ * risk π R F) * (1/2:ℝ)^N := by
  have hr' : 0 < R := by linarith
  let T (j : ℕ) := depart R N u w j ∩ spells R N w
  let S (j : ℕ) := ⋃ q, leaps (depart R N u w j) F R N u (j+q) ∩ spells R N w
  have hm (j) : MeasurableSet (T j) := (depart_early R N u w j).1.inter
    (MeasurableSet.iInter (measurable_matched R N w))
  have hd : Pairwise (Disjoint on T) :=
    fun _ _ hij => disjoint_left.mpr fun _ hi hj => hij (depart_unique hi.1 hj.1)
  have he : loss R N u w F ≤ᵐ[source π] (⋃ j, S j) := by
    filter_upwards [terminates hp hr' N] with ω ht
    rintro ⟨hw,i,hi,hf⟩
    have ha : active (path R N i ω) := by
      by_cases hl : live (path R N i ω).2.1
      · exact Or.inl hl
      · have hb := hi.1
        rw [remain,ite_eq_right hl] at hb
        exact Or.inr (by omega)
    have htime := ((stopping ht).2 i).mp ha
    obtain ⟨j,hj,hb⟩ := visits i htime.le (u+1) hi.1.le hu
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i-j,?_⟩⟩
    rw [Nat.add_sub_of_le hj]
    exact ⟨⟨⟨mem_iInter.mp hw j,hb⟩,⟨hi.1,hi.2.1⟩,hf,hi.2.2.1.1⟩,hw⟩
  have hc := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (stripCost_pos hτ hπ).le)
    (risk_nonneg hr hp F)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((sum_compare_right (source π) (S := S) hd hm hc (depart_loss hr hp hτ hπ N u w hF)).trans ?_)
  rw [← word_probability hp hr' N w]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset fun _ => inter_subset_right)) hc

end
end KiwiLean.P5a.Crossing.Dual.Launch