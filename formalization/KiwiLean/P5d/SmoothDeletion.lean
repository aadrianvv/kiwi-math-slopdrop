import KiwiLean.P5d.SmoothTest
import KiwiLean.P5d.RawPosition
import KiwiLean.P5d.GapScore

/-! A coordinate's deletion price counts only its contribution
to a single fixed maximizing chain. Taking the sum over all Haar
coordinates costs at most m+1 per retained time. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
open scoped Classical
noncomputable section

variable {m d : ℕ}

def needed (m t : ℕ) : Finset (Idx m) :=
  if ht : t < 2^m then support ⟨t,ht⟩ else ∅

theorem needed_size (m t : ℕ) : (needed m t).card ≤ m+1 := by
  unfold needed
  split
  · exact support_size _
  · simp

def restricted (g : ℝ) (s : Finset ℕ) (w : Coeff m d) :=
  optimum s (Chain (GapStep g) (position w))

theorem restricted_attained (g : ℝ) (s : Finset ℕ) (w : Coeff m d) :
    ∃ u ⊆ s, Chain (GapStep g) (position w) u ∧ u.card = restricted g s w :=
  optimum_attained s _ (by simp [Chain])

theorem restricted_mono (g : ℝ) {s t : Finset ℕ} (h : s ⊆ t) (w : Coeff m d) :
    restricted g s w ≤ restricted g t w := by
  obtain ⟨u,hu,hc,he⟩ := restricted_attained g s w
  exact he.symm.trans_le (le_optimum (hu.trans h) hc)

theorem restricted_measurable (g : ℝ) (s : Finset ℕ) :
    Measurable (restricted (d := d) (m := m) g s) := by
  apply measurable_of_Ici
  intro r
  let U := s.powerset.filter (fun u ↦ r ≤ u.card)
  have he : {w : Coeff m d | r ≤ restricted g s w} =
      ⋃ u ∈ U, {w | Chain (GapStep g) (position w) u} := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    constructor
    · intro hr
      obtain ⟨u,hu,hc,he⟩ := restricted_attained g s w
      exact ⟨u,mem_filter.mpr ⟨mem_powerset.mpr hu,he.symm ▸ hr⟩,hc⟩
    · rintro ⟨u,hu,hc⟩
      obtain ⟨hs,hr⟩ := mem_filter.mp hu
      exact hr.trans (le_optimum (mem_powerset.mp hs) hc)
  change MeasurableSet {w : Coeff m d | r ≤ restricted g s w}
  rw [he]
  have hm (i : ℕ) (r : Fin d) : Measurable (fun w : Coeff m d ↦ position w i r) :=
    (measurable_pi_apply r).comp ((vector_walk_measurable i).comp
      ((extendWord_measurable _).comp (reconstruct_measurable d m)))
  apply U.measurableSet_biUnion
  intro u _
  simp only [Chain,GapStep,Set.ofPred_forall]
  iterate 6 (apply MeasurableSet.iInter; intro)
  exact measurableSet_lt ((hm _ _).add measurable_const) (hm _ _)

def survives (i : Idx m) := (range (2^m)).filter (fun t ↦ i ∉ needed m t)

theorem survives_eq (g : ℝ) {i : Idx m} {x y : Coeff m d} (h : Avoid i x y) :
    restricted g (survives i) x = restricted g (survives i) y := by
  have he (t : ℕ) (ht : t ∈ survives i) : position x t = position y t := by
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    let j : Idx m := ⟨t,mem_range.mp ht⟩
    rw [needed,dite_eq_left (mem_range.mp ht)] at hi
    exact (position_local j x y (fun a ha ↦ h a (fun hz ↦ hi (hz ▸ ha)))).1
  have aux (w v : Coeff m d) (hv : ∀ t ∈ survives i, position w t = position v t) :
      restricted g (survives i) w ≤ restricted g (survives i) v := by
    obtain ⟨u,hu,hc,ha⟩ := restricted_attained g (survives i) w
    rw [← ha]
    apply le_optimum hu
    intro a ha b hb hab
    rw [← hv a (hu ha),← hv b (hu hb)]
    exact hc a ha b hb hab
  exact (aux x y he).antisymm (aux y x (fun t ht ↦ (he t ht).symm))

private theorem total_charge (m : ℕ) (u : Finset ℕ) :
    (∑ i : Idx m, (u.filter (fun t ↦ i ∈ needed m t)).card) ≤ (m+1)*u.card := by
  calc
    _ = ∑ i : Idx m, ∑ t ∈ u, if i ∈ needed m t then 1 else 0 := by
      simp [sum_boole]
    _ = ∑ t ∈ u, (needed m t).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      simp
    _ ≤ ∑ _t ∈ u, (m+1) := sum_le_sum (fun t _ ↦ needed_size m t)
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

def gain (g : ℝ) (w : Coeff m d) : ℝ :=
  (restricted g (range (2^m)) w : ℝ)

theorem gain_priced (g : ℝ) : Priced ((2:ℝ)^m) ((m:ℝ)+1) (gain (d := d) (m := m) g) := by
  have ht (s : Finset ℕ) (hs : s ⊆ range (2^m)) :
      Test ((2:ℝ)^m) (fun w : Coeff m d ↦ (restricted g s w:ℝ)) := by
    refine ⟨(measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp (restricted_measurable g s),fun _ ↦ Nat.cast_nonneg _,?_⟩
    intro w
    have hw : restricted g s w ≤ 2^m :=
      (optimum_le _ _).trans ((card_le_card hs).trans_eq (card_range _))
    exact_mod_cast hw
  refine ⟨ht _ (Subset.refl _),fun i w ↦ (restricted g (survives i) w:ℝ),
    fun _ ↦ ht _ (filter_subset _ _),
    fun _ _ ↦ Nat.cast_le.mpr (restricted_mono _ (filter_subset _ _) _),
    fun _ _ _ h ↦ congrArg (fun n : ℕ ↦ (n:ℝ)) (survives_eq g h),?_⟩
  intro w
  obtain ⟨u,hu,hc,he⟩ := restricted_attained g (range (2^m)) w
  have hgain : gain g w = (u.card:ℝ) := congrArg (fun n : ℕ ↦ (n:ℝ)) he.symm
  have hle (i : Idx m) :
      gain g w - (restricted g (survives i) w:ℝ) ≤
        ((u.filter (fun t ↦ i ∈ needed m t)).card:ℝ) := by
    let v := u.filter (fun t ↦ i ∉ needed m t)
    have hv : v ⊆ survives i := fun _ h ↦
      mem_filter.mpr ⟨hu (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have hh : v.card ≤ restricted g (survives i) w := by
      apply le_optimum hv
      exact fun _ ha _ hb ↦ hc _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    rw [hgain,sub_le_iff_le_add]
    exact_mod_cast (card_filter_add_card_filter_not (s := u)
      (fun t ↦ i ∈ needed m t)).symm.le.trans (Nat.add_le_add_left hh _)
  refine (sum_le_sum (fun i _ ↦ hle i)).trans ?_
  rw [hgain,← Nat.cast_sum]
  exact_mod_cast total_charge m u

#print axioms gain_priced
end
end KiwiLean.P5d.Hybrid
