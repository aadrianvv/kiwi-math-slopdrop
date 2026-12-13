import KiwiLean.P5a.LaunchStop

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Function

variable {M d a b : ℝ} {w : ℕ → Bool} {J : Set ℝ}

theorem window_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hu : w k = true)
    (hJ : MeasurableSet J) (hpos : ∀ x ∈ J, 0 ≤ x)
    (hM : M ≤ d) (hd : d < R) (N m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ z, |z| ≤ d → a ≤ land π R m (J.indicator 1) z ∧ land π R m (J.indicator 1) z ≤ b) :
    a * (π.real (near M)/2) * (source π).real (selected R d N k w) ≤
      (source π).real (window R d N k w J m) ∧
    (source π).real (window R d N k w J m) ≤
      2*b * (source π).real (selected R d N k w) := by
  let S (j : ℕ) := start R d N k w j ∩ spells R N w
  let T (j : ℕ) := trial (start R d N k w j) R d N k j w J m
  have hs : Pairwise (Disjoint on S) :=
    disjoint_shards (R := R) (d := d) (N := N) (k := k) (w := w) fun _ => inter_subset_left
  have ht : Pairwise (Disjoint on T) :=
    disjoint_shards (R := R) (d := d) (N := N) (k := k) (w := w) fun _ _ h => h.1.1.1
  have hm (j : ℕ) : MeasurableSet (S j) :=
    (start_early R d N k w j).1.inter (MeasurableSet.iInter (measurable_matched R N w))
  have hi (j) := trial_mass hp hr hu hJ hpos hM hd (start_early R d N k w j)
    (fun _ hw => hw) m ha hb hl
  exact ⟨sum_compare (source π) (S := S) ht (trial_meas R d N k w hJ m)
    (mul_nonneg ha (div_nonneg measureReal_nonneg (by norm_num))) (fun j => (hi j).1),
    sum_compare_right (source π) (S := T) hs hm (by positivity) (fun j => (hi j).2)⟩

theorem window_pair (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hu : w k = true)
    (hJ : MeasurableSet J) (hpos : ∀ x ∈ J, 0 ≤ x)
    (N : ℕ) (d : ℝ) (m n : ℕ) (hb : 0 ≤ b) (hl : ∀ z, land π R n (J.indicator 1) z ≤ b) :
    (source π).real (window R d N k w J m ∩ window R d N k w J (m+n)) ≤
      2*b * (source π).real (window R d N k w J m) := by
  let T (j : ℕ) := trial (start R d N k w j) R d N k j w J m
  let U (j : ℕ) := trial (start R d N k w j) R d N k j w J (m+n)
  have ht : Pairwise (Disjoint on T) :=
    disjoint_shards (R := R) (d := d) (N := N) (k := k) (w := w) fun _ _ h => h.1.1.1
  have he : window R d N k w J m ∩ window R d N k w J (m+n) = ⋃ j, T j ∩ U j := by
    refine subset_antisymm ?_ (iUnion_inter_subset (s := T) (t := U))
    rintro ω ⟨h₁,h₂⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    have hij := start_unique hi.1.1.1 hj.1.1.1
    subst j
    exact mem_iUnion.mpr ⟨i,hi,hj⟩
  rw [he]
  exact sum_compare_right (source π) ht (trial_meas R d N k w hJ m) (by positivity)
    (fun j => trial_pair hp hr hu hJ hpos (start_early R d N k w j) (fun _ hw => hw.1) m n hb hl)

theorem window_align (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    (ht : ∃ n, ¬ active (path R N n ω)) (hh : ω ∈ window R d N k w J m) :
    ∃ i, flight k (path R N i ω) ∧ ticket R N i ω < time R N ω ∧
      walk (output R N ω) (ticket R N i ω) - site R N w (k+1) ∈ J := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact ⟨j+1+m,hj.1.2.1,hit_align hr hp ht hj.2 hj.1.2⟩

theorem window_order (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    {l : ℕ} (h : l < k) {K : Set ℝ}
    (hi : ω ∈ window R d N k w J m) (hj : ω ∈ window R d N l w K n) :
    ∃ i j, ω ∈ hit R N k J i ∧ ω ∈ hit R N l K j ∧ ticket R N i ω < ticket R N j ω := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi
  obtain ⟨j,hj⟩ := mem_iUnion.mp hj
  exact ⟨i+1+m,j+1+n,hi.1.2,hj.1.2,order_hits hr hp h hi.1.2 hj.1.2⟩

end
end KiwiLean.P5a.Crossing.Dual.Launch