import KiwiLean.P6b.ThresholdBox
import KiwiLean.P6a.GridUpper

/-! The rounded threshold cover has subexponential cost. A weighted
powerset bound avoids Stirling, binomial entropy or a rate condition
stronger than a sublinear number of recorded vertices. -/
namespace KiwiLean.P6b
open Finset Filter Real KiwiLean.P6a
open scoped Classical
noncomputable section

def shortMasks (V : Type) [Fintype V] (L : ℕ) : Finset (Finset V) :=
  (univ : Finset V).powerset.filter (fun R ↦ R.card ≤ L)

/-- Every mask of size at most L contributes at least u^L in the
expansion of (1+u)^n, for 0 ≤ u ≤ 1. -/
theorem shortMasks_weight (V : Type) [Fintype V] (L : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((shortMasks V L).card:ℝ) * u^L ≤ (1+u)^Fintype.card V := by
  calc
    _ = ∑ _ ∈ shortMasks V L, u^L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ R ∈ shortMasks V L, u^R.card := by
      apply Finset.sum_le_sum
      intro R hR
      have hh : R.card ≤ L := (mem_filter.mp hR).2
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
      rw [hd,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hu _) (pow_le_one₀ hu hu')
    _ ≤ ∑ R ∈ (univ : Finset V).powerset, u^R.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_one_add (f := fun _ : V ↦ u) univ).symm

theorem shortMasks_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (V : Type) [Fintype V] (L : ℕ), (L:ℝ) ≤ δ * Fintype.card V →
      ((shortMasks V L).card:ℝ) ≤ exp ((Fintype.card V:ℝ)*ε) := by
  let u := min 1 (ε/2)
  have hu : 0 < u := lt_min zero_lt_one (half_pos hε)
  have hu' : u ≤ 1 := min_le_left _ _
  have hlu := Real.log_nonpos hu.le hu'
  have hp : 0 < 1-log u := by linarith
  refine ⟨(ε/2)/(1-log u),by positivity,?_⟩
  intro V _ L hL
  let n := Fintype.card V
  have hL' := mul_le_mul_of_nonneg_right hL hp.le
  rw [mul_right_comm,div_mul_cancel₀ _ hp.ne'] at hL'
  have hh : log (1+u) ≤ ε/2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+u by positivity)
    linarith only [this,show u ≤ ε/2 from min_le_right _ _]
  have hw : (n:ℝ)*log (1+u) ≤ (n:ℝ)*ε + (L:ℝ)*log u := by
    have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)
    change (L:ℝ)*(1-log u) ≤ ε/2*(n:ℝ) at hL'
    linarith only [hL',h₁,Nat.cast_nonneg (α := ℝ) L]
  have he : (1+u)^n ≤ exp ((n:ℝ)*ε)*u^L := by
    calc
      _ = exp ((n:ℝ)*log (1+u)) := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      _ ≤ exp ((n:ℝ)*ε + (L:ℝ)*log u) := Real.exp_le_exp.mpr hw
      _ = _ := by rw [Real.exp_add,Real.exp_nat_mul (log u) L,Real.exp_log hu]
  exact le_of_mul_le_mul_right ((shortMasks_weight V L u hu.le hu').trans he) (pow_pos hu L)

/-- A code consists of integer upper endpoints and the recorded vertices. -/
def thresholdRecords (V I : Type) [Fintype V] [Fintype I] [DecidableEq I] (L : ℕ) :=
  ((univ : Finset (I → Fin (Fintype.card V+1))).filter
    (fun b ↦ (∑ i, (b i).val) ≤ Fintype.card V + Fintype.card I)) ×ˢ shortMasks V L

theorem record_card_le (V I : Type) [Fintype V] [Fintype I] [DecidableEq I] (L : ℕ) :
    (thresholdRecords V I L).card ≤
      (Fintype.card V+1)^Fintype.card I * (shortMasks V L).card := by
  rw [thresholdRecords,card_product]
  apply Nat.mul_le_mul_right
  refine (Finset.card_le_univ _).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin]

/-- Uniform in the vertex type, with fixed number of parts. -/
theorem record_count (I : Type) [Fintype I] [DecidableEq I] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (L : ℕ), N ≤ Fintype.card V →
      (L:ℝ) ≤ δ * Fintype.card V →
      ((thresholdRecords V I L).card:ℝ) ≤ exp ((Fintype.card V:ℝ)*ε) := by
  obtain ⟨δ,hδ,hm⟩ := shortMasks_exp (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (polynomial_exp (Fintype.card I) (half_pos hε))
  refine ⟨δ,hδ,N,?_⟩
  intro V _ L hn hL
  have h₁ : ((thresholdRecords V I L).card:ℝ) ≤
      ((Fintype.card V:ℝ)+1)^Fintype.card I * (shortMasks V L).card := by
    exact_mod_cast record_card_le V I L
  refine (h₁.trans (mul_le_mul (hN _ hn) (hm V L hL) (by positivity) (by positivity))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem record_cover {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype I] [DecidableEq I] (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, Fintype.card I * editRadius G c < (colorPart c i).card)
    (x : V → ℝ) (hx : Feasible G x) (hx₀ : ∀ v, 0 ≤ x v) :
    ∃ p ∈ thresholdRecords V I
        (editRadius G c + Fintype.card I * ((Fintype.card I-1)*editRadius G c)),
      ∀ v ∉ p.2, (Fintype.card V:ℝ)*x v ≤ (p.1 (c v)).val := by
  obtain ⟨b,hb,hsum,R,hR,hcover⟩ := rounded_threshold_box G c hsize x hx hx₀
  let B (i : I) : Fin (Fintype.card V+1) := ⟨b i,Nat.lt_succ_of_le (hb i)⟩
  exact ⟨(B,R),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsum⟩,
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hR⟩⟩,hcover⟩

#print axioms record_count
#print axioms record_cover
end
end KiwiLean.P6b
