module

public import KiwiLean.P5a.SpreadExtract
public import KiwiLean.P5a.SpreadMean
public import KiwiLean.P5a.SpreadWidth
public import KiwiLean.P5a.FineSharp

/-! # Sharp upper power from a positive bounded-density restriction -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

theorem Component.sharp {L : ℕ} {G : Set (ℕ → ℝ)} {B D : ℝ} (hc : Component X μ L G B D)
    (h : ClockLaw X μ) (hL : 0 < L) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ P * √n * (log n)^(3/4:ℝ) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨j,hj⟩ := h.padded_root
  obtain ⟨C,hC,ho⟩ := (h.fixed_of_fine h.fine_event).power j
  have hq : μ.real (sample X ⁻¹' Gᶜ) < 1 := by
    rw [Set.preimage_compl,measureReal_compl (hc.mark.meas.preimage h.toIID.sample_meas),
      probReal_univ]
    linarith only [hc.positive]
  have hb := hc.hB
  have hd := hc.hD
  obtain ⟨P,hP,hp⟩ := exists_widths hL (j+1) (by positivity : 0 ≤ D*(2*B+3)+3)
    hC measureReal_nonneg hq
  apply h.toIID.upper_of_dyadic_rpow (by norm_num : (0:ℝ) ≤ 3/4) hP
  filter_upwards [ho,hp] with N hN hwidth
  obtain ⟨F,hF,hr⟩ := hj N
  obtain ⟨Q,hQ,hocc⟩ := hN
  obtain ⟨J,M,hM,hend,hcost,hcount,hbudget⟩ := hwidth
  rw [← Nat.add_assoc] at hcost hcount hbudget
  refine le_trans (hc.mean h hL (by positivity : 0 < (2:ℕ)^(N+j+1))
    (by positivity : 0 < ((2:ℕ)^N)^2) (z := -(2^(N+j) : ℤ)) hM hend hcount hbudget
    hF hQ (by simpa only [Int.cast_neg] using hr) ?_) hcost
  intro ω hω
  refine (hocc ω hω).trans ?_
  have he : (N:ℝ)^(2*(3/4:ℝ)) = (scale N)^2 := by
    rw [mul_comm (2:ℝ),show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_mul_natCast (by positivity)]
    rfl
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (by omega : N ≤ N+j+1)) hC.le) (sq_nonneg _)

/-- The hypothesis here is exactly a positive submeasure of one finite
block law dominated by Lebesgue measure. -/
theorem upper_of_dominated (h : CenteredWalk X μ) {L : ℕ} (hL : 0 < L)
    {σ : Measure ℝ} (hle : σ ≤ μ.map (fun ω => walk (sample X ω) L))
    (hp : 0 < σ Set.univ) (hv : σ ≤ volume) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ n : ℕ in atTop, meanLis X μ n ≤ P * √n * (log n)^(3/4:ℝ) := by
  obtain ⟨c,hc,hY⟩ := h.normalize
  obtain ⟨G,B,D,H⟩ := scaled_component h.toIID hc hle hp hv
  simpa only [meanLis_scale_pos hc] using H.sharp hY hL

end KiwiLean.P5a.Spread
