module

public import KiwiLean.P5a.SpreadTrial
public import KiwiLean.P5a.SpreadCore
public import KiwiLean.P5a.FineTail

/-! # The common exceptional event and the mean of the whole walk -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

variable {L J : ℕ} {G : Set (ℕ → ℝ)} {B D : ℝ}

private theorem cheap_tail (hH : 0 < H) (hM : 0 < M) :
    exp (-(128 * ((H*M : ℕ) : ℝ)) / 4) ≤ 1 / (16*(H:ℝ)) := by
  have hh : (H:ℝ) ≤ ((H*M : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right H hM
  rw [neg_div,exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) H]) (add_one_le_exp _)

private theorem ages_union [IsProbabilityMeasure μ] {E : ℕ → ℕ → Set Ω}
    (hH : 0 < H) (hcount : (L:ℝ)*((J:ℝ)+1)^2 ≤ H)
    (he : ∀ k r, μ.real (E k r) ≤ 1/(16*(H:ℝ))) :
    μ.real (⋃ k ∈ range (J+1), ⋃ r ∈ range (L*(k+1)), E k r) ≤ 1/16 := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range (J+1), ((L:ℝ)*((J:ℝ)+1))*(1/(16*(H:ℝ))) := by
      refine sum_le_sum fun k hk => (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_sum (fun r _ => he k r)).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hkj : (k:ℝ) ≤ J := by exact_mod_cast (show k ≤ J from Nat.le_of_lt_succ (mem_range.mp hk))
      gcongr
    _ = ((L:ℝ)*((J:ℝ)+1)^2)/(16*H) := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hcount]

theorem Component.mean (hc : Component X μ L G B D) (h : ClockLaw X μ)
    (hL : 0 < L) (hH : 0 < H) (hn : 0 < n) {z : ℤ}
    {M : ℕ → ℕ} (hM : ∀ k, 0 < M k) (hlast : M J = 1)
    (hcount : (L:ℝ)*((J:ℝ)+1)^2 ≤ H)
    {U : ℝ} (hu : ∀ k : ℕ,
      ((D*(2*B+3)+3)*μ.real (sample X ⁻¹' Gᶜ)^k)*U/M k ≤
        128*((H:ℝ)*M k)/(2*(exp 1-1)))
    {F Q : Set Ω} (hF : μ.real F ≤ 1/8) (hQ : μ.real Q ≤ 1/8)
    (hr : ∀ ω ∉ F, ∀ t ≤ n, (z:ℝ)+1 ≤ walk (sample X ω) t ∧
      walk (sample X ω) t ≤ (z:ℝ)+H-1)
    (ho : ∀ ω ∉ Q, occupation (clock μ (X 0)) (walk (sample X ω)) n z H ≤ U) :
    meanLis X μ n ≤
      8 * (↑(L*(J+1) + ∑ k ∈ range (J+1), L*(k+1)*(128*(H*M k)) : ℕ) : ℝ) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  choose a ha hs hsum he using
    fun k => hc.envelopes h.toIID J k (hM k) (fun hh => hh.symm ▸ hlast)
  let E (k r) := Exceptional X μ z H (M k) n (L*(k+1)) r (age L J k G) (a k)
  let R := ⋃ k ∈ range (J+1), ⋃ r ∈ range (L*(k+1)), E k r
  have hR : μ.real R ≤ 1/16 := by
    refine ages_union (E := E) hH hcount fun k r => ?_
    exact (trial_tail (he k) (age_mark hc.mark J k) h (ha k) (hs k) z r
      (by positivity) hH (hM k) n).trans (cheap_tail hH (hM k))
  have hfail : μ.real (F ∪ (Q ∪ R)) < 1/2 := by
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    linarith only [hF,hQ,hR,measureReal_union_le (μ := μ) Q R]
  refine h.toIID.mean_le_of_event hn hfail ?_
  intro ω hω
  have hf : ω ∉ F := fun hw => hω (Or.inl hw)
  have hq : ω ∉ Q := fun hw => hω (Or.inr (Or.inl hw))
  have hd : ω ∉ R := fun hw => hω (Or.inr (Or.inr hw))
  have hm := (h.maxOccupation_le_root (r := z) (n := n) hH (walk (sample X ω))
    (fun t ht => hr ω hf t ht.le)).trans (ho ω hq)
  have h₀ := maxOccupation_nonneg (clock_nonneg (h.square.integrable (by norm_num)) h.centered)
    hH (walk (sample X ω)) n
  apply Nat.cast_le.mpr
  refine lis_cover hL (sample X ω) G J (fun k => 128*(H*M k)) ?_
  intro s hm' k hk r hr'
  by_contra! hbad
  apply hd
  refine Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),
    Set.mem_iUnion₂.mpr ⟨r,mem_range.mpr hr',⟨s,hm',hbad.le⟩,?_,?_⟩⟩
  · intro t ht
    obtain ⟨hl,hh⟩ := hr ω hf t ht
    constructor <;> linarith only [hl,hh]
  · have hb := hc.hB
    have hd' := hc.hD
    have hq' : 0 ≤ μ.real (sample X ⁻¹' Gᶜ) := measureReal_nonneg
    unfold Budget
    rw [Nat.cast_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul (hsum k) hm h₀ (by positivity))
      (Nat.cast_nonneg _)).trans (hu k)

end KiwiLean.P5a.Spread
