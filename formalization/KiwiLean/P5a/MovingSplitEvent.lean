module

public import KiwiLean.P5a.MovingSplit

/-! # Dense comparisons for the error terms of the moving variance bound

Use two labels per spatial parent, with its clock repeated for its two
children. Only spatial order is fixed; the intervals selected on the
path can attain the worst comparison discrepancy at each child. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real ClockGrid DenseScan

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d m n : ℕ} {r : ℤ} {ρ C : ℝ}

private theorem parent_order {p q : ClockNode (m+1)} (hm : m < d)
    (ho : left r d p + width d (m+1) ≤ left r d q) :
    block r d (clockParent p) = block r d (clockParent q) ∨
    ∀ x ∈ block r d (clockParent p), ∀ y ∈ block r d (clockParent q), x ≤ y := by
  by_cases he : clockParent p = clockParent q
  · exact Or.inl (by rw [he])
  right
  intro x hx y hy
  have h₀ := block_separated (r := r) hm.le he
  obtain ⟨a,ha⟩ := block_nonempty r d p
  obtain ⟨b,hb⟩ := block_nonempty r d q
  have ha' := parent_subset hm p ha
  have hb' := parent_subset hm q hb
  simp only [block, mem_Ico] at ha hb ha' hb' hx hy
  omega

noncomputable def splitBudget (d : ℕ) (ρ B : ℝ) :=
  B * (2:ℝ)^d * (√(2*ρ*log (2*ρ)) + 2*log (2*ρ))

theorem ClockLaw.dense_errors (h : ClockLaw X μ) (hn : 2 ≤ n) (hm : m < d)
    (hL : log n ≤ (2:ℝ)^m) (hρ : 1 ≤ ρ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * ρ →
      LevelErrors (clock μ (X 0)) (walk (sample X ω)) n r d m
        (splitBudget d ρ (movingConstant μ X C)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨f,ho,hs⟩ := ordered_level r (show m+1 ≤ d from hm)
  let G := fun i => block r d (clockParent (f i))
  let B := fun i => block r d (f i)
  let s := C * (width d (m+1) : ℝ)
  have hc' := zero_lt_one.trans_le hC
  have hs₀ : 0 < s := mul_pos hc' (Nat.cast_pos.mpr (width_pos _ _))
  have hs₁ : ((2:ℕ):ℝ)*s = C * width d m := by
    unfold s
    rw [width_split hm, Nat.cast_mul]
    ring
  have hs₂ := (le_mul_of_one_le_left (Nat.cast_nonneg _) hC).trans hs₁.ge
  have hH : (2:ℝ)^d = ((2^m:ℕ):ℝ) * width d m := by exact_mod_cast (width_mul hm.le).symm
  obtain ⟨E,hE,he⟩ := h.dense_comparison (N := 2^m) (q := 2) hn (width_pos d m)
    (one_le_pow₀ (by decide)) (by decide) hρ hH hC
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hL) hs₂ hs₁.le
    (fun _ : Unit => []) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => G) (fun _ => B) (fun _ => G)
  refine ⟨E,hE,?_⟩
  intro ω hω hocc
  let S := walk (sample X ω)
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hb : OrderedBound (DensePolicy.P μ X G ω) (2^(m+1)) n ((2:ℝ)^d*ρ) := by
    have hh := OrderedBound.of_blocks (M := 2^(m+1)) (n := n) (B := G) (r := r)
      hK S (by positivity : 0 < (2:ℕ)^d) (fun _ _ => block_nonempty _ _ _)
      (fun _ _ => block_subset hm.le _) (fun i j hij hj => parent_order hm (ho i j hij hj))
    exact fun a b ha hab => (hh a b ha hab).trans hocc
  apply levelErrors_of_ordered ho hs
  intro a b hab hord
  have hv : Valid (DensePolicy.P μ X G ω) s a b (2^(m+1)) n :=
    ⟨hs₀, fun i _ => parentClock_valid hK hc' hc S r d (f i), hab,
      fun i hi => hord i (i+1) (Nat.lt_succ_self _) hi⟩
  have hlog := log_nonneg (by linarith : 1 ≤ 2*ρ)
  have hw (i) : (width d m : ℝ) ≤ ((2:ℕ):ℝ) * (B i).card := by
    unfold B
    rw [card_block, width_split hm, Nat.cast_mul]
  have hw' (i) : (width d m : ℝ) ≤ ((2:ℕ):ℝ) * (G i).card := by
    unfold G
    rw [card_block]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  rw [← pow_succ (2:ℕ) m] at he
  have hsum := he ω hω () a b (by simp only [List.length_nil, Nat.cast_zero]; positivity)
    hv hb (fun i _ => ⟨left r d (clockParent (f i)),rfl⟩) (fun _ _ => block_nonempty _ _ _)
    (fun _ _ => block_nonempty _ _ _) (fun _ _ => parent_subset hm _)
    (fun _ _ => Subset.rfl) (fun i _ => hw i) (fun i _ => hw' i)
  simpa only [G, B, nodeClock, parentClock, splitBudget, movingConstant, Nat.cast_ofNat] using hsum

/-- Two consecutive applications supply all the split errors of (5). -/
theorem ClockLaw.split_errors (h : ClockLaw X μ) (hn : 2 ≤ n) (hm : m+1 < d)
    (hL : log n ≤ (2:ℝ)^m) (hρ : 1 ≤ ρ)
    (hC : 1 ≤ C) (hc : ∀ x, clock μ (X 0) x ≤ C/2) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 2 * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      occupation (clock μ (X 0)) (walk (sample X ω)) n r (2^d) ≤ (2:ℝ)^d * ρ →
      ∀ z : ℕ → ℤ, Monotone z → ∃ e : ClockNode (m+1) → ℝ,
        (∑ p, e p) ≤ 2 * splitBudget d ρ (movingConstant μ X C) ∧
        ∀ p, SplitErrors (clock μ (X 0)) (walk (sample X ω)) z n r d p (e p) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨E,hE,he⟩ := h.dense_errors hn (show m < d by omega) hL hρ hC hc r
  obtain ⟨F,hF,hf⟩ := h.dense_errors hn hm
    (hL.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))) hρ hC hc r
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (two_mul _).symm),?_⟩
  intro ω hω hocc z hz
  rw [two_mul]
  exact (he ω (fun a => hω (Or.inl a)) hocc).split (hf ω (fun a => hω (Or.inr a)) hocc) hz

end KiwiLean.P5a
