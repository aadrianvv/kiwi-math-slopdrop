import KiwiLean.P5a.DualLanding

/-! Local two-block one-hit estimate. The two remaining free-law
inputs are a uniform k-step upper and a central 2k-step lower.
There is no moment hypothesis beyond the second. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory
noncomputable section

variable {μ : Measure ℝ} {π : Measure Proposal} {R L z V m : ℝ} {f q : ℝ → ℝ}

def Interior (μ : Measure ℝ) (π : Measure Proposal) (q : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ (b : Proposal), L ≤ b.1 → L ≤ b.2 → ∀ g : ℝ → ℝ, Test g →
    (∀ y, y ≤ -b.1 → g y = 0) → (∀ y, b.2 ≤ y → g y = 0) →
      (∫ y, q y * g y ∂μ) ≤ ∫ p, quote g (clipped p b) (clipped p b) ∂π

theorem discount_test (hv : 0 ≤ V) (hm : 0 < m) (hL : 0 < L) :
    Test (discount V m L) := by
  refine ⟨by unfold discount; fun_prop,fun y ↦ ⟨le_max_right _ _,?_⟩⟩
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

theorem discount_cost (hm : 0 < m) (hL : 0 < L) (V y : ℝ) :
    (1-discount V m L y)*L^2 ≤ V/m*|y| := by
  have hh : 1 - V * |y| / (m*L^2) ≤ discount V m L y := le_max_left _ _
  refine (mul_le_mul_of_nonneg_right (sub_le_comm.mp hh) (sq_nonneg L)).trans_eq ?_
  field_simp

theorem interior_rule {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (h : Balanced A B m) (ha : Integrable (fun x ↦ x^2) A)
    (hb : Integrable (fun x ↦ x^2) B)
    (hA : (∫ a, a^2 ∂A) ≤ V) (hB : (∫ b, b^2 ∂B) ≤ V) (hL : 0 < L) :
    Interior (singleLaw (biased A B m)) (biased A B m) (discount V m L) L := by
  let : IsProbabilityMeasure (biased A B m) := h.probability
  intro b hl hu g hg hleft hright
  have hv := (integral_nonneg (μ := A) (fun x ↦ sq_nonneg x)).trans hA
  have ht := (discount_test hv h.pos hL).mul hg
  have hn : Test (fun a ↦ discount V m L (-a) * g (-a)) :=
    ⟨ht.1.comp measurable_neg,fun _ ↦ ht.2 _⟩
  rw [fresh_test h.live_biased ht,h.quote_integral
    (bounded_test (μ := A) hn.1 hn.2) (bounded_test (μ := B) ht.1 ht.2)]
  exact h.killed_discount ha hb hA hB hL hl hu hg.1 hg.2 hleft hright

variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ]

theorem tight_le_land (hp : ∀ᵐ p ∂π, live p) (hq : Test q) (hf : Test f)
    (hi : Interior μ π q L) (hL : 0 < L) (hr : 5*L ≤ R)
    (n : ℕ) (x z : ℝ) (hz : |z-x| ≤ 3*L) :
    tight μ q L n f x z ≤ land π R n f z := by
  induction n generalizing x z with
  | zero =>
    rw [tight]
    split
    next hx =>
      have hw : |z| < R := by
        obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
        obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
        rw [abs_lt]
        constructor <;> linarith
      rw [land,ite_eq_left hw]
    · exact ((land_test hp hf R 0).2 z).1
  | succ n ih =>
    rw [tight]
    split
    next hx =>
      have hw : |z| < 4*L := by
        obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
        obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
        rw [abs_lt]
        constructor <;> linarith
      obtain ⟨hl,hu⟩ := abs_lt.mp hw
      have hs := (land_test hp hf R n).shift z
      have he := vanishing π R n f z
      rw [land,ite_eq_left (show |z| < R by linarith)]
      refine le_trans ?_ (hi (edges R z) (by change L ≤ R+z; linarith)
        (by change L ≤ R-z; linarith) _ hs he.1 he.2)
      refine integral_mono (hq.mul (tight_next μ hq hf L n x z)).int (hq.mul hs).int ?_
      intro y
      exact mul_le_mul_of_nonneg_left (ih (x+y) (z+y) (by simpa using hz)) (hq.2 y).1
    · exact ((land_test hp hf R _).2 z).1

theorem tight_mono_zone (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hq : Test q) (hf : Test f) (hg : Test g) (L : ℝ) (n : ℕ) (x z : ℝ)
    (he : ∀ w, |w| < L → f (z+(w-x)) ≤ g (z+(w-x))) :
    tight μ q L n f x z ≤ tight μ q L n g x z := by
  induction n generalizing x z with
  | zero =>
    rw [tight,tight]
    split
    next hx => simpa using he x hx
    · exact le_rfl
  | succ n ih =>
    rw [tight,tight]
    split
    · refine integral_mono (hq.mul (tight_next μ hq hf L n x z)).int
        (hq.mul (tight_next μ hq hg L n x z)).int (fun y ↦ ?_)
      refine mul_le_mul_of_nonneg_left (ih (x+y) (z+y) ?_) (hq.2 y).1
      intro w hw
      rw [show z+y+(w-(x+y)) = z+(w-x) by ring]
      exact he w hw
    · exact le_rfl

theorem two_blocks_le_land (hp : ∀ᵐ p ∂π, live p) (hq : Test q) (hf : Test f)
    (hi : Interior μ π q L) (hL : 0 < L) (hr : 5*L ≤ R)
    (n : ℕ) (hz : |z| ≤ 2*L) :
    safe μ q L n (safe μ q L n f) z ≤ land π R (n+n) f z := by
  rw [land_add]
  have hs : Test (safe μ q L n f) := tight_test μ hq hf L n 0
  have hg := land_test hp hf R n
  refine le_trans (tight_mono_zone μ hq hs hg L n 0 z ?_)
    (tight_le_land hp hq hg hi hL hr n 0 z (by rw [sub_zero]; linarith))
  intro w hw
  refine tight_le_land hp hq hf hi hL hr n 0 _ ?_
  rw [sub_zero,sub_zero]
  exact (abs_add_le z w).trans (by linarith)

theorem one_hit (hp : ∀ᵐ p ∂π, live p) (hm : Moments μ) (hq : Test q) (hf : Test f)
    (hi : Interior μ π q L) (hL : 0 < L) (hr : 5*L ≤ R)
    {K : ℝ} (hk : 0 ≤ K) (hpay : ∀ y, (1-q y)*L^2 ≤ K*|y|)
    (n : ℕ) (hz : |z| ≤ 2*L) {C c t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ w, free μ n f w ≤ C*t) (hl : c*t ≤ free μ (n+n) f z)
    (hsmall : 4*C*(n*cost μ K) ≤ c*L^2) :
    c*t/2 ≤ land π R (n+n) f z := by
  have h₁ := two_blocks hm hq hf hL hk hpay n hu z
  have h₂ := two_blocks_le_land hp hq hf hi hL hr n hz
  have herr : 2 * (C*t/L^2 * (n*cost μ K)) ≤ c*t/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hsmall ht]
  linarith only [h₁,h₂,herr,hl]

#print axioms interior_rule
#print axioms one_hit
end
end KiwiLean.P5a.Crossing.Dual.Local
