import KiwiLean.S0005.ConeLocal

/-! # Almost sure accumulation of cuts with a common incoming wedge -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter Topology
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {s K t : ℝ}

private theorem extend_wedge {ω : Ω} (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) 1) (z : W 0 ω = 0)
    (w : ∀ u ∈ Icc 0 t, Ends.wedge K
      (history (segment W 0 s) 1 ω t - history (segment W 0 s) 1 ω u)) :
    ∀ u ∈ Icc 0 (t*s), Ends.wedge K (W (t*s) ω - W u ω) := by
  have ts : t*s < s := mul_lt_of_lt_one_left hs ht.2
  have eq (x : ℝ) (hx : x ∈ Icc 0 s) :
      W x ω = (√s:ℂ) * history (segment W 0 s) 1 ω (x/s) := by
    simpa only [z,sub_zero] using seg_value W ω hs hx
  intro u hu
  have du : u/s ∈ Icc 0 t := ⟨div_nonneg hu.1 hs.le,(div_le_iff₀ hs).mpr hu.2⟩
  rw [eq (t*s) ⟨(mul_pos ht.1 hs).le,ts.le⟩,eq u ⟨hu.1,hu.2.trans ts.le⟩,
    mul_div_cancel_right₀ _ hs.ne',← mul_sub]
  obtain ⟨l,r⟩ := w _ du
  simp only [Ends.wedge,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine ⟨mul_nonneg (sqrt_nonneg _) l,?_⟩
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left r (sqrt_nonneg _)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem wedged_initial (h : Brownian μ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0:ℝ) 1, t < ε ∧ divides (fun u => W u ω) t ∧
        ∀ u ∈ Icc 0 t, Ends.wedge K (W t ω - W u ω) := by
  obtain ⟨K,kp,a,ap,A,m,q,b⟩ := wedged_local h
  refine ⟨K,kp,?_⟩
  have d : 1 ≤ a^2 := by nlinarith
  have g := launch h ap m q (fun f ha c z => by
    obtain ⟨_,_,_,x,_⟩ := b f ha c z
    exact x)
  filter_upwards [h.start,h.continuous,g.recurrent h] with ω z c many
  intro ε ep
  obtain ⟨i,⟨⟨o,_⟩,far⟩,lt⟩ := (many.and_eventually
    ((instant_limit d).eventually (gt_mem_nhds ep))).exists
  have sp := instant_pos (a^2) i
  have hi := (instant_mem d i).2
  obtain ⟨t,ht,near,_,cut,w⟩ := b _ o (seg_cont c le_rfl sp.le hi) (seg_zero ..)
  have ts := mul_lt_of_lt_one_left sp ht.2
  exact ⟨_,⟨mul_pos ht.1 sp,ts.trans_le hi⟩,ts.trans lt,
    extend_cut ⟨sp,hi⟩ ap ht z c near cut far,extend_wedge sp ht z w⟩

#print axioms wedged_initial
end KiwiLean.S0005.Cut
