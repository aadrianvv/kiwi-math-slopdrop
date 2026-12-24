module

public import KiwiLean.P5a.SpreadResidue

/-! # Exact covering by ages and residues

Class k<J starts with a good block, followed by k bad blocks. Class J
places no restriction on the first block. The extra block there gives
a uniform time indexing, at cost only one more discarded block. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

variable {L J k : ℕ} {G : Set (ℕ → ℝ)}

def bad (L : ℕ) (G : Set (ℕ → ℝ)) : ℕ → Set (ℕ → ℝ)
  | 0 => Set.univ
  | k+1 => Gᶜ ∩ (shift L) ⁻¹' bad L G k

def age (L J k : ℕ) (G : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  (if k = J then Set.univ else G) ∩ (shift L) ⁻¹' bad L G k

theorem bad_mark (hG : Mark L G) (k : ℕ) : Mark (L*k) (bad L G k) := by
  induction k with
  | zero => exact ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  | succ k ih =>
    refine ⟨hG.meas.compl.inter (ih.meas.preimage (measurable_shift L)),?_⟩
    intro x y he
    rw [Nat.mul_succ] at he
    exact and_congr (not_congr (hG.agrees x y (fun i hi => he i (by omega))))
      (ih.agrees (shift L x) (shift L y) (fun i hi => he (L+i) (by omega)))

theorem age_mark (hG : Mark L G) (J k : ℕ) : Mark (L*(k+1)) (age L J k G) := by
  have hb := bad_mark hG k
  have h₀ : Mark L (if k = J then Set.univ else G) := by
    split
    · exact ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
    · exact hG
  refine ⟨h₀.meas.inter (hb.meas.preimage (measurable_shift L)),?_⟩
  intro x y he
  rw [Nat.mul_succ] at he
  exact and_congr (h₀.agrees x y (fun i hi => he i (by omega)))
    (hb.agrees (shift L x) (shift L y) (fun i hi => he (L+i) (by omega)))

theorem bad_mass (h : IID X μ) (hG : Mark L G) (k : ℕ) :
    μ.real (sample X ⁻¹' bad L G k) = μ.real (sample X ⁻¹' Gᶜ)^k := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  induction k with
  | zero => simp [bad]
  | succ k ih =>
    rw [bad, Set.preimage_inter,Set.preimage_preimage]
    refine (h.factor (k := L) hG.meas.compl (bad_mark hG k).meas
      (fun x y he => not_congr (hG.agrees x y he))).trans ?_
    rw [ih,pow_succ']

private theorem move (x : ℕ → ℝ) {k t : ℕ} (ht : L*(k+1) ≤ t) :
    shift L (shift (t-L*(k+1)) x) = shift (t-L*k) x := by
  have he : t-L*(k+1)+L = t-L*k := by rw [Nat.mul_succ] at ht ⊢; omega
  funext i
  simp only [shift,← Nat.add_assoc,he]

theorem age_cover (G : Set (ℕ → ℝ)) (x : ℕ → ℝ) {t : ℕ} (ht : L*(J+1) ≤ t) :
    ∃ k ≤ J, shift (t-L*(k+1)) x ∈ age L J k G := by
  by_contra hex
  have hb (k) (hk : k ≤ J) : shift (t-L*k) x ∈ bad L G k := by
    induction k with
    | zero => trivial
    | succ k ih =>
      have hu := (Nat.mul_le_mul_left L (show k+1 ≤ J+1 by omega)).trans ht
      have hf : shift L (shift (t-L*(k+1)) x) ∈ bad L G k :=
        (move x hu).symm ▸ ih (by omega)
      refine ⟨fun hg => hex ⟨k,by omega,?_,hf⟩,hf⟩
      rw [ite_eq_right (show k ≠ J by omega)]
      exact hg
  refine hex ⟨J,le_rfl,?_,?_⟩
  · rw [ite_eq_left rfl]
    exact Set.mem_univ _
  · change shift L (shift (t-L*(J+1)) x) ∈ bad L G J
    rw [move x ht]
    exact hb J le_rfl

theorem lis_cover (hL : 0 < L) (x : ℕ → ℝ) (G : Set (ℕ → ℝ)) (J : ℕ) (R : ℕ → ℕ)
    (hu : ∀ s : Finset ℕ, MonotoneOn (walk x) (s : Set ℕ) →
      ∀ k ≤ J, ∀ r < L*(k+1), (selected (L*(k+1)) r n (age L J k G) x s).card ≤ R k) :
    lis n x ≤ L*(J+1) + ∑ k ∈ range (J+1), L*(k+1)*R k := by
  apply lis_le
  intro s hs hm
  let V (k r : ℕ) := (selected (L*(k+1)) r n (age L J k G) x s).image
    (fun i => base r (L*(k+1)) i + L*(k+1))
  let W (k) := (range (L*(k+1))).biUnion (V k)
  have hc : s ⊆ range (L*(J+1)) ∪ (range (J+1)).biUnion W := by
    intro t ht
    apply mem_union.mpr
    by_cases h : t < L*(J+1)
    · exact Or.inl (mem_range.mpr h)
    obtain ⟨k,hk,hg⟩ := age_cover G x (not_lt.mp h)
    have hkt := (Nat.mul_le_mul_left L (Nat.succ_le_succ hk)).trans (not_lt.mp h)
    obtain ⟨r,hr,i,hi,he⟩ := trial_cover (by positivity) hkt (mem_range.mp (hs ht)).le
    refine Or.inr (mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_biUnion.mpr
      ⟨r,mem_range.mpr hr,mem_image.mpr ⟨i,mem_selected.mpr ⟨hi,?_,?_⟩,he⟩⟩⟩)
    · rw [he]
      exact ht
    · rw [← he,Nat.add_sub_cancel] at hg
      exact hg
  refine (card_le_card hc).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ?_)) _
  intro k hk
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ range (L*(k+1)), R k :=
      sum_le_sum fun r hr => card_image_le.trans (hu s hm k (Nat.le_of_lt_succ (mem_range.mp hk)) r (mem_range.mp hr))
    _ = _ := by simp

end KiwiLean.P5a.Spread
