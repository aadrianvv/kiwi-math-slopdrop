import KiwiLean.P5a.LatticePool

/-! Exact ties replace the increasing fine intervals needed by the
continuous branch. The ticket times still increase strictly. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory Set Local Launch
noncomputable section

variable {N : ℕ} {R h D : ℝ} {π : Measure Proposal} [IsProbabilityMeasure π]

def Ordered (R : ℝ) (r : Table N) : Prop :=
  ∀ w, ∀ k ∈ r w, ∀ l ∈ r w, l < k →
    site R N (expand w) (k+1) = site R N (expand w) (l+1) ∨
    site R N (expand w) (k+1)+R ≤ site R N (expand w) (l+1)

theorem pool_slots (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hh : 0 < h) (hh' : h ≤ R)
    (hg : ∀ᵐ ω ∂source π, ∀ i, output R N ω i ∈ zmultiples h)
    (r : Table N) (hsize : ∀ w, ((r w).card:ℝ) ≤ D) (ho : Ordered R r) :
    ∀ᵐ ω ∂source π, ∃ (S : Finset ℕ) (t : ℕ → ℕ), (S.card:ℝ) ≤ D ∧
      (∀ i < N, ω ∈ pool R h r (N-1-i) → i ∈ S ∧ t i < time R N ω) ∧
      ∀ i j, i < j → j < N →
        ω ∈ pool R h r (N-1-i) → ω ∈ pool R h r (N-1-j) →
        t i < t j ∧ walk (output R N ω) (t i) ≤ walk (output R N ω) (t j) := by
  filter_upwards [complete_words hp hr N,terminates hp hr N,ae_all_iff.mpr (live_slot hp),hg]
    with ω hw ht hl hg'
  obtain ⟨w,hs,hu⟩ := hw
  let S := (Finset.range N).filter (fun i ↦ N-1-i ∈ r w)
  have hcard : S.card ≤ (r w).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ N-1-i) ?_ ?_
    · exact fun _ hi ↦ (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      change N-1-i = N-1-j at he
      omega
  have he (k : ℕ) : ∃ j : ℕ, ω ∈ pool R h r k →
      k ∈ r w ∧ ω ∈ hit R N k (Ico 0 h) j := by
    by_cases h' : ω ∈ pool R h r k
    · obtain ⟨v,hv⟩ := mem_iUnion.mp h'
      obtain ⟨hk,hw,j,hj⟩ := rowHit_data hv
      have heq := hu v hw
      subst v
      exact ⟨j,fun _ ↦ ⟨hk,hj⟩⟩
    · exact ⟨0,fun h'' ↦ (h' h'').elim⟩
  choose j hj using he
  let t (i : ℕ) := ticket R N (j (N-1-i)) ω
  refine ⟨S,t,(Nat.cast_le.mpr hcard).trans (hsize w),?_,?_⟩
  · intro i hi h'
    obtain ⟨hk,hk'⟩ := hj _ h'
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hk⟩,
      (hit_align hr hl ht (w := expand w) hs hk').1⟩
  · intro i l hil hl' hi hv
    obtain ⟨hk,hk'⟩ := hj _ hi
    obtain ⟨hm,hm'⟩ := hj _ hv
    have hu' : N-1-l < N-1-i := by omega
    refine ⟨order_hits hr hl hu' hk' hm',?_⟩
    have ha := (hit_align hr hl ht (w := expand w) hs hk').2
    have hb := (hit_align hr hl ht (w := expand w) hs hm').2
    rcases ho _ _ hk _ hm hu' with heq|hsep
    · rw [heq] at ha
      exact (one_value hh (walk_axis hg' (t i)) (walk_axis hg' (t l)) ha hb).le
    · unfold t
      linarith only [ha.2,hb.1,hsep,hh']

#print axioms pool_slots
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
