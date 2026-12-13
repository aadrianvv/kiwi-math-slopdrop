module

public import KiwiLean.P5a.DensePolicy
public import KiwiLean.P5a.DenseRealized
public import KiwiLean.P5a.DenseBudget
public import KiwiLean.P5a.DenseScale
public import KiwiLean.P5a.DenseSigns

/-! Simultaneous comparison of block clocks on ordered time intervals.
Only the list of spatial choices is fixed in advance. The time intervals and
their corresponding scan description may depend on the whole trajectory. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory Real DenseScan
open scoped Classical

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {M n w : ℕ} {s : ℝ}

theorem ClockLaw.dense_raw (h : ClockLaw X μ) (hn : 2 ≤ n) (hw : 0 < w)
    (M : ℕ) (s : ℝ) (f : κ → List Bool) (hi : Function.Injective f)
    (G B F : κ → ℕ → Finset ℤ) (σ : κ → ℕ → ℝ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E, ∀ i : κ, ∀ a b : ℕ → ℕ,
      ∀ D : ℝ, Valid (DensePolicy.P μ X (G i) ω) s a b M n →
      OrderedBound (DensePolicy.P μ X (G i) ω) M n D →
      (∀ j < M, |σ i j| ≤ 1) → (∀ j < M, ∃ l : ℤ, G i j = Ico l (l+w)) →
      (∀ j < M, (B i j).Nonempty) → (∀ j < M, (F i j).Nonempty) →
      (∀ j < M, B i j ⊆ G i j) → (∀ j < M, F i j ⊆ G i j) →
      ∀ q : ℝ, (∀ j < M, (w:ℝ) ≤ q * (B i j).card) →
      (∀ j < M, (w:ℝ) ≤ q * (F i j).card) →
      let S := walk (sample X ω)
      let U := ((PolicyCode.pair (f i, code (records (DensePolicy.P μ X (G i) ω)
        s a b M))).length : ℝ) + log n
      |∑ j ∈ range M, σ i j * ∑ t ∈ Ico (a j) (b j),
        (blockClock (clock μ (X 0)) (B i j) (S t) - blockClock (clock μ (X 0)) (F i j) (S t))| ≤
        (M:ℝ)*(2*(w:ℝ)+8*q*s) +
          56 * (√(8 * (1 + ∫ x, X 0 x ^ 2 ∂μ) * w * D * U) + 4*w*U) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let p := fun i : κ × List (ℕ × ℕ) =>
    DensePolicy.policy μ X M (G i.1) (B i.1) (F i.1) (σ i.1) s i.2
  obtain ⟨E,hE,hp⟩ := h.moving_policy_code hn _ (PolicyCode.pair_comp_injective hi code_injective)
    p (fun _ => (w:ℝ)) (fun _ => DensePolicy.predictable h _ _ _ _ _ _ _ _)
    (fun _ => by exact_mod_cast hw)
  refine ⟨E,hE,?_⟩
  intro ω hω i a b D v hD hσ hG hB hF hb hf q hqb hqf
  let S := walk (sample X ω)
  let l := records (DensePolicy.P μ X (G i) ω) s a b M
  have hw' : ∀ t < n, (p (i,l)).width t ω ≤ w := by
    intro t _
    apply DensePolicy.width_le _ _ _ _ _ _ _ _ _ _ _ hσ _ hb hf (v.active_exclusive t)
    intro j hj
    obtain ⟨u,hu⟩ := hG j hj
    exact ⟨u,hu.subset⟩
  have hv : (p (i,l)).variance μ X n ω ≤ 8 * (1 + ∫ x, X 0 x ^ 2 ∂μ) * w * D := by
    simp only [MovingPolicy.variance, MovingPolicy.varianceAt, p,
      DensePolicy.eval μ X M (G i) (B i) (F i) (σ i) s l hB hF]
    exact v.realized_variance h.square h.centered h.near S (fun _ _ _ => rfl)
      hσ hG hB hF hb hf (hD a b v.bounds (fun _ _ => v.interval_order))
  have hs := hp ω hω (i,l) hw' _ hv
  simp only [p, DensePolicy.obs μ X M (G i) (B i) (F i) (σ i) s l hB hF] at hs
  have he := v.realized_error (h.square.integrable (by norm_num)) h.centered S
    (fun _ _ _ => rfl) hσ hG hB hF hb hf hqb hqf
  have hr := add_le_add he hs
  exact (abs_add_le _ _).trans hr |> fun r => by simpa only [S,l,sub_add_cancel] using r

/-- Uniform comparison for dense labels, including arbitrary choices of
signs and intervals made after observing the path. -/
theorem ClockLaw.dense_comparison (h : ClockLaw X μ) {N q : ℕ} {C H ρ : ℝ}
    (hn : 2 ≤ n) (hw : 0 < w) (hN : 1 ≤ N) (hq : 1 ≤ q) (hρ : 1 ≤ ρ)
    (hH : H = N*(w:ℝ)) (hC : 1 ≤ C) (hL : log n ≤ N)
    (hs : (w:ℝ) ≤ q*s) (hs' : (q:ℝ)*s ≤ C*w)
    (f : κ → List Bool) (hi : Function.Injective f)
    (G B F : κ → ℕ → Finset ℤ) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n:ℝ)^10 ∧ ∀ ω ∉ E, ∀ i : κ, ∀ a b : ℕ → ℕ,
      ((f i).length : ℝ) ≤ C*N*q*log (2*ρ) →
      Valid (DensePolicy.P μ X (G i) ω) s a b (N*q) n →
      OrderedBound (DensePolicy.P μ X (G i) ω) (N*q) n (H*ρ) →
      (∀ j < N*q, ∃ l : ℤ, G i j = Ico l (l+w)) →
      (∀ j < N*q, (B i j).Nonempty) → (∀ j < N*q, (F i j).Nonempty) →
      (∀ j < N*q, B i j ⊆ G i j) → (∀ j < N*q, F i j ⊆ G i j) →
      (∀ j < N*q, (w:ℝ) ≤ (q:ℝ) * (B i j).card) →
      (∀ j < N*q, (w:ℝ) ≤ (q:ℝ) * (F i j).card) →
      let S := walk (sample X ω)
      let A := 8 * (1 + ∫ x, X 0 x ^ 2 ∂μ)
      let D := 100*(C+12)
      (∑ j ∈ range (N*q), |∑ t ∈ Ico (a j) (b j),
        (blockClock (clock μ (X 0)) (B i j) (S t) - blockClock (clock μ (X 0)) (F i j) (S t))|) ≤
        (20*C + 56*(√(A*D)+4*D)) * H * (√(q*ρ*log (2*ρ)) + q*log (2*ρ)) := by
  let g := fun i : DenseSigns.κ (N*q) × κ => PolicyCode.pair (DenseSigns.code i.1, f i.2)
  have hg : Function.Injective g := PolicyCode.pair_comp_injective DenseSigns.code_injective hi
  obtain ⟨E,hE,hp⟩ := h.dense_raw hn hw (N*q) s g hg (fun i => G i.2)
    (fun i => B i.2) (fun i => F i.2) (fun i => DenseSigns.sign i.1)
  refine ⟨E,hE,?_⟩
  intro ω hω i a b hf v hD hG hB hF hb hsub hqb hqf
  dsimp only
  apply DenseSigns.sum_abs_le
  intro u
  have hr := hp ω hω (u,i) a b (H*ρ) v hD (DenseSigns.abs_sign_le u)
    hG hB hF hb hsub q hqb hqf
  have hu : ((g (u,i)).length : ℝ) ≤ (C+12)*N*q*log (2*ρ) := by
    have hh := PolicyCode.pair_length (DenseSigns.code u, f i)
    simp only [DenseSigns.code_length, Nat.cast_mul] at hh
    have hp' : 1 ≤ (N:ℝ)*q := by exact_mod_cast Nat.mul_pos hN hq
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at he
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*ρ by linarith)
    have ht := mul_le_mul_of_nonneg_left (show 1/2 ≤ log (2*ρ) by linarith)
      (by positivity : 0 ≤ (N:ℝ)*q)
    exact hh.trans (by linarith only [hf,ht,hp'])
  have ht := DenseScan.pair_length g (u,i) _ hN hq hρ (by linarith : 1 ≤ C+12) hL hu
    (v.records_cost hD hρ hH hs)
  have hx : 0 ≤ ∫ x, X 0 x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := log_nonneg hn'
  have hH' : 0 ≤ H := by rw [hH]; positivity
  have hz := DenseScan.radius (by positivity : 0 ≤ 8*(1+∫ x, X 0 x ^ 2 ∂μ))
    (by positivity : 0 ≤ 100*(C+12)) hρ (Nat.cast_nonneg w) hH
    (by positivity : 0 ≤ 8*(1+∫ x, X 0 x ^ 2 ∂μ)*(w:ℝ)*(H*ρ))
    (by rw [mul_assoc _ H ρ]) ht (by positivity)
  exact (le_abs_self _).trans (hr.trans ((add_le_add
    (DenseScan.deterministic_error hρ hH hC hs') hz).trans_eq (by ring)))

end KiwiLean.P5a
