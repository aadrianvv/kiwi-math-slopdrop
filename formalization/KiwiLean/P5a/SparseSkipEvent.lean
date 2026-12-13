module

public import KiwiLean.P5a.SparseSkip
public import KiwiLean.P5a.MovingComparison

/-! # One event bounds all skipped-mark errors at a spatial level

The array has 12 slots per width-b block, and each encompassing
window has length 8b. In the dense comparison this is q=96. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid DenseScan SparseReplay

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d j n : ℕ} {ρ C : ℝ}

noncomputable def skipBudget (d : ℕ) (ρ B : ℝ) :=
  B * (2:ℝ)^d * (√(96*ρ*log (2*ρ)) + 96*log (2*ρ))

theorem ClockLaw.skip_slots (h : ClockLaw X μ) (hn : 2 ≤ n) (hj : 3 ≤ j) (hd : j ≤ d)
    (hL : log n ≤ (2:ℝ)^(j-3)) (hρ : 1 ≤ ρ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * ρ →
      SlotBound (clock μ (X 0)) (walk (sample X ω)) n r d j
        (skipBudget d ρ (movingConstant μ X (12*C))) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let G := window r d j
  let F := predecessor r d j
  let B := candidate r d j
  let w := 8 * width d j
  let s := C * (width d j : ℝ)
  let N := (2:ℕ)^(j-3)
  have heq : N * 8 = 2^j := by
    change 2^(j-3) * 2^3 = (2:ℕ)^j
    rw [← pow_add,Nat.sub_add_cancel hj]
  have hslots : N * 96 = 2^j * 12 := by omega
  have hwidth : N * w = 2^d := by
    unfold w
    rw [← mul_assoc,heq,width_mul hd]
  have hH : (2:ℝ)^d = (N:ℝ) * w := by exact_mod_cast hwidth.symm
  have hw : 0 < w := Nat.mul_pos (by decide) (width_pos _ _)
  have hp := zero_lt_one.trans_le hC
  have hs : 0 < s := mul_pos hp (Nat.cast_pos.mpr (width_pos _ _))
  have hs₁ : ((96:ℕ):ℝ)*s = (12*C) * w := by
    unfold s w
    push_cast
    ring
  have h₀ : 1 ≤ 12*C := by linarith
  have hs₂ := (le_mul_of_one_le_left (Nat.cast_nonneg w) h₀).trans hs₁.ge
  obtain ⟨E,hE,he⟩ := h.dense_comparison (N := N) (q := 96) hn hw
    (one_le_pow₀ (by decide)) (by decide) hρ hH h₀
    (by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using hL) hs₂ hs₁.le
    (fun _ : Unit => []) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => G) (fun _ => B) (fun _ => F)
  refine ⟨E,hE,?_⟩
  intro ω hω hocc a b hab ho
  let S := walk (sample X ω)
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hD : OrderedBound (DensePolicy.P μ X G ω) (N*96) n ((2:ℝ)^d*ρ) := by
    have hh := OrderedBound.of_sliding (M := N*96) (n := n) (r := r)
      hK S (by positivity : 0 < (2:ℕ)^d) hw (windowLeft r d j)
      (fun i _ => window_bounds hj hd r i) (windowLeft_mono r d j)
    exact fun l u hi hu => (hh l u hi hu).trans hocc
  have hv : Valid (DensePolicy.P μ X G ω) s a b (N*96) n := by
    refine ⟨hs, ?_, fun i _ => hab i, fun i _ => ho i (i+1) (Nat.lt_succ_self i)⟩
    intro i _
    have hne : (G i).Nonempty := card_pos.mp (by unfold G; rw [window_card]; exact hw)
    refine ⟨hs,fun t => blockClock_nonneg hK (G i) (S t),?_⟩
    intro t
    change blockClock (clock μ (X 0)) (G i) (S t) ≤ s/2
    unfold blockClock
    apply expect_le hne
    intro x _
    have h₁ : 1 ≤ (width d j : ℝ) := Nat.one_le_cast.mpr (width_pos _ _)
    unfold cellClock s
    linarith only [hc (S t - x), hc (S t - (x+1 : ℤ)), le_mul_of_one_le_right hp.le h₁]
  have hsize {Z : Finset ℤ} (hz : width d j ≤ Z.card) :
      (w:ℝ) ≤ ((96:ℕ):ℝ) * Z.card := by
    unfold w
    exact_mod_cast (show 8 * width d j ≤ 96 * Z.card by omega)
  have hlog := log_nonneg (by linarith : 1 ≤ 2*ρ)
  have ht := he ω hω () a b (by simp only [List.length_nil,Nat.cast_zero]; positivity)
    hv hD (fun i _ => ⟨windowLeft r d j i,rfl⟩)
    (fun i _ => card_pos.mp ((width_pos _ _).trans_le (candidate_spec r d j i).2))
    (fun i _ => card_pos.mp ((width_pos _ _).trans_le (predecessor_spec r d j i).2))
    (fun i _ => (candidate_spec r d j i).1) (fun i _ => (predecessor_spec r d j i).1)
    (fun i _ => hsize (candidate_spec r d j i).2) (fun i _ => hsize (predecessor_spec r d j i).2)
  simpa only [hslots,B,F,skipBudget,movingConstant,Nat.cast_ofNat] using ht

end KiwiLean.P5a
