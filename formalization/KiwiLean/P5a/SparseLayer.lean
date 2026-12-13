module

public import KiwiLean.P5a.SparseReplay
public import KiwiLean.P5a.MovingMask

/-! # A predictable sparse layer of moving-versus-block comparisons

The record stream, selected nodes, reference blocks and weights are
fixed before replay. A single active node pays at most the enclosing
width times its weight, even for an unrealizable record stream. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open MeasureTheory Finset ClockGrid SparseGrid
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {m d n w : ℕ} {r : ℤ} {c : ℝ} {z : ℕ → ℤ}

abbrev Term (m : ℕ) := Σ _ : ClockNode m, ℤ

noncomputable def layer (μ : Measure Ω) (X : ℕ → Ω → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (l : Records) (B : ClockNode m → Finset ℤ)
    (a : ClockNode m → ℝ) : MovingPolicy Ω (Term m) where
  terms _ := S.sigma B
  A k := position μ X S r d c l k.1
  B k _ _ := (k.2 : ℝ) + 1/2
  W k t ω := if live μ X S r d c l k.1 t ω then a k.1 / (B k.1).card else 0

theorem layer_predictable (h : ClockLaw X μ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (l : Records) (B : ClockNode m → Finset ℤ)
    (a : ClockNode m → ℝ) (n : ℕ) :
    (layer μ X S r d c l B a).Predictable (walkPast h.meas) n :=
  ⟨fun t _ k _ => measurable_position h S r d c l k.1 t,
   fun _ _ _ _ => measurable_const, fun t _ k _ =>
     Measurable.ite (measurable_live h S r d c l k.1 t) measurable_const measurable_const⟩

private theorem midpoint (μ : Measure Ω) (Y : Ω → ℝ) (s y : ℝ) (i : ℤ) :
    interpolatedNoise μ Y s ((i:ℝ) + 1/2) y =
      (clockNoise μ Y (s - i) y + clockNoise μ Y (s - (i+1 : ℤ)) y) / 2 := by
  have hi : (i:ℝ) + 1/2 ∈ Set.Icc (i:ℝ) (i+1) := ⟨by linarith, by linarith⟩
  rw [interpolatedNoise, interpolate_on_cell _ hi]
  ring

private theorem mean_block (μ : Measure Ω) (Y : Ω → ℝ) (s y x a : ℝ)
    {B : Finset ℤ} (hb : B.Nonempty) :
    ∑ i ∈ B, a / B.card * (x - interpolatedNoise μ Y s ((i:ℝ) + 1/2) y) =
      a * (x - blockNoiseAt μ Y s B y) := by
  simp_rw [midpoint]
  rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← expect_eq_sum_div_card,
    expect_sub_distrib, expect_const hb]
  rfl

theorem layer_eval (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (hd : m+1 ≤ d) (hz : IsSchedule r (2^d) z) (S : Finset (ClockNode (m+1)))
    (B : ClockNode (m+1) → Finset ℤ) (hB : ∀ p ∈ S, (B p).Nonempty)
    (a : ClockNode (m+1) → ℝ) (n t : ℕ) (ω : Ω) (y : ℝ) :
    let l := encode μ X S r d c z n ω
    let K := clock μ (X 0)
    let R := walk (sample X ω)
    let J := canonicalCuts K R z n r d c (m+1)
    let U := canonicalTarget K R z n r d c (m+1)
    (layer μ X S r d c l B a).eval μ X t ω y =
      ∑ p ∈ S, a p * maskedNoise μ (X 0) R (B p) (J p) (U p) t y := by
  intro l K R J U
  simp only [MovingPolicy.eval, layer, sum_sigma, movingDifference]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := decode h hc hC hd hz hp n t ω
  by_cases ht : t ∈ J p
  · have hl : live μ X S r d c l p t ω := h₁.mpr ht
    have hu : position μ X S r d c l p t ω = U p t := h₂ ht
    simp only [maskedNoise, ite_eq_left ht, ite_eq_left hl, hu]
    exact mean_block μ (X 0) (R t) y _ _ (hB p hp)
  · have hl : ¬live μ X S r d c l p t ω := fun a => ht (h₁.mp a)
    simp only [maskedNoise, ite_eq_right ht, ite_eq_right hl, zero_mul, mul_zero, sum_const_zero]

theorem live_unique (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    {S : Finset (ClockNode (m+1))} {p q : ClockNode (m+1)} (hp : p ∈ S) (hq : q ∈ S)
    {l : Records} {t : ℕ} {ω : Ω} (ha : live μ X S r d c l p t ω)
    (hb : live μ X S r d c l q t ω) : p = q := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  have hv (u) (hu : u ∈ S) :
      ClockCut.Valid (DensePolicy.P μ X (source S r d) ω (indexOf S r d u))
        (spacing S r d c (indexOf S r d u)) := by
    unfold DensePolicy.P source spacing scanWidth
    rw [(indexOf_spec hu r d).2]
    exact parentClock_valid hK hc hC _ r d u
  have hi := DenseDecode.active_unique (hv p hp) (hv q hq) ha hb
  have he : (⟨m+1,p⟩ : Leaf) = ⟨m+1,q⟩ :=
    (indexOf_spec hp r d).2.symm.trans ((congrArg (label S r d) hi).trans (indexOf_spec hq r d).2)
  exact eq_of_heq (Sigma.mk.inj he).2

private theorem midpoint_distance {B : Finset ℤ} {p : ClockNode m} {x : ℝ}
    (hx : x ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (hb : block r d p ⊆ B) {l : ℤ} (hl : B ⊆ Ico l (l+w)) (i : ℤ) (hi : i ∈ B) :
    |x - ((i:ℝ) + 1/2)| ≤ w := by
  have hw := width_pos d m
  have ha := mem_Ico.mp (hl (hb (show left r d p ∈ block r d p from
    mem_Ico.mpr ⟨le_rfl,by omega⟩)))
  have hb' := mem_Ico.mp (hl (hb (show left r d p + width d m - 1 ∈ block r d p from
    mem_Ico.mpr ⟨by omega,by omega⟩)))
  have h₁ : (l:ℝ) ≤ left r d p := by exact_mod_cast ha.1
  have h₂ : (left r d p : ℝ) + (width d m : ℝ) ≤ (l:ℝ) + w := by
    exact_mod_cast (show left r d p + width d m ≤ l + w by omega)
  have hi' := mem_Ico.mp (hl hi)
  have h₃ : (l:ℝ) ≤ i := by exact_mod_cast hi'.1
  have h₄ : (i:ℝ) + 1 ≤ (l:ℝ) + w := by
    exact_mod_cast (show i + 1 ≤ l + w by omega)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hx.1,hx.2]

theorem layer_width (h : ClockLaw X μ) (hc : 0 < c) (hC : ∀ x, clock μ (X 0) x ≤ c/2)
    (S : Finset (ClockNode (m+1))) (r : ℤ) (d : ℕ) (l : Records)
    (B : ClockNode (m+1) → Finset ℤ) (hb : ∀ p ∈ S, block r d p ⊆ B p)
    (hl : ∀ p ∈ S, ∃ u : ℤ, B p ⊆ Ico u (u+w))
    (a : ClockNode (m+1) → ℝ) (ha : ∀ p ∈ S, |a p| ≤ 2) (t : ℕ) (ω : Ω) :
    (layer μ X S r d c l B a).width t ω ≤ 2 * w := by
  simp only [MovingPolicy.width, layer, sum_sigma]
  by_cases he : ∃ p ∈ S, live μ X S r d c l p t ω
  · obtain ⟨p,hp,hp'⟩ := he
    rw [sum_eq_single_of_mem p hp]
    · obtain ⟨u,hu⟩ := hl p hp
      have hn := (block_nonempty r d p).mono (hb p hp)
      simp only [ite_eq_left hp']
      rw [← mul_sum, abs_div, Nat.abs_cast, div_mul_eq_mul_div, mul_div_assoc,
        ← expect_eq_sum_div_card]
      exact mul_le_mul (ha p hp)
        (expect_le hn (midpoint_distance (position_bounds μ X S r d c l p t ω) (hb p hp) hu))
        (expect_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    · intro q hq hqp
      have hh : ¬ live μ X S r d c l q t ω := fun hq' => hqp (live_unique h hc hC hq hp hq' hp')
      simp only [ite_eq_right hh, abs_zero, zero_mul, sum_const_zero]
  · have hh (p) (hp : p ∈ S) : ¬ live μ X S r d c l p t ω := fun a => he ⟨p,hp,a⟩
    rw [sum_eq_zero]
    · positivity
    intro p hp
    simp only [ite_eq_right (hh p hp), abs_zero, zero_mul, sum_const_zero]

end KiwiLean.P5a.SparseReplay
