import KiwiLean.P5a.Scale

/-! A two-boundary martingale kernel for crossing windows. The strip
barrier bounds expected launches without a CLT, a Brownian realization
or any uniformity over a sequence of finer rational grids. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

/-- Move left by l or right by u, preserving the current mean. -/
def gamble (l u x y : ℝ) : ℝ := (u*x + l*y)/(l+u)

variable {l u s d δ R : ℝ}

theorem gamble_affine (hl : 0 < l) (hu : 0 < u) (x v : ℝ) :
    gamble l u (x-v*l) (x+v*u) = x := by
  rw [gamble,div_eq_iff (by positivity)]
  ring

theorem gamble_square (hl : 0 < l) (hu : 0 < u) (x : ℝ) :
    gamble l u ((x-l)^2) ((x+u)^2) = x^2 + l*u := by
  rw [gamble,div_eq_iff (by positivity)]
  ring

/-- Distance d is measured inwards from the designated edge of the
crossing. The constant δ² is surrendered when either edge is reached. -/
def strip (s δ d : ℝ) : ℝ := s^2 + δ^2 - (max (s-d) 0)^2

def alive (R s δ d : ℝ) : ℝ :=
  if d = 0 ∨ d = R then 0 else strip s δ d

theorem strip_range (hs : 0 ≤ s) (hd : 0 ≤ d) :
    δ^2 ≤ strip s δ d ∧ strip s δ d ≤ s^2 + δ^2 := by
  have hh : max (s-d) 0 ≤ s := max_le (sub_le_self _ hd) hs
  unfold strip
  exact ⟨by linarith only [pow_le_pow_left₀ (le_max_right _ _) hh 2],
    sub_le_self _ (sq_nonneg _)⟩

theorem alive_le (hs : 0 ≤ s) (hd : 0 ≤ d) :
    alive R s δ d ≤ strip s δ d := by
  unfold alive
  split
  · exact (sq_nonneg _).trans (strip_range hs hd).1
  · exact le_rfl

theorem strip_tangent (s δ d x : ℝ) :
    strip s δ x ≤ strip s δ d + 2 * max (s-d) 0 * (x-d) := by
  unfold strip
  rcases le_total d s with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hh := mul_le_mul_of_nonneg_left (le_max_left (s-x) (0:ℝ)) (sub_nonneg.mpr h)
    linarith only [hh,sq_nonneg (max (s-x) 0 - (s-d))]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (max (s-x) 0)]

def launch (R s δ d l u : ℝ) : ℝ :=
  gamble l u (alive R s δ (d-l)) (alive R s δ (d+u))

theorem launch_le (hs : 0 ≤ s) (hl : 0 < l) (hu : 0 < u) (hld : l ≤ d) :
    launch R s δ d l u ≤ strip s δ d := by
  have h₁ := (alive_le (R := R) (δ := δ) hs (sub_nonneg.mpr hld)).trans
    (strip_tangent s δ d (d-l))
  have h₂ := (alive_le (R := R) (δ := δ) hs (show 0 ≤ d+u by linarith)).trans
    (strip_tangent s δ d (d+u))
  rw [launch,gamble,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,mul_le_mul_of_nonneg_left h₂ hl.le]

/-- At a launch in the strip, if both observation barriers are at
least δ away then the expected potential drops by at least δ²/2.
A shorter move must be a crossing exit, paying the terminal charge. -/
theorem launch_drop (hd : d ≤ s) (hδ : 0 < δ)
    (hl : 0 < l) (hu : 0 < u) (hld : l ≤ d)
    (he : l < δ → d-l = 0) (he' : u < δ → d+u = R) :
    launch R s δ d l u ≤ strip s δ d - δ^2/2 := by
  have hd₀ := hl.le.trans hld
  have hs := hd₀.trans hd
  let V := strip s δ d
  let v := 2 * (s-d)
  have h₁ : alive R s δ (d-l) ≤ V - v*l - l^2 := by
    refine (alive_le hs (sub_nonneg.mpr hld)).trans_eq ?_
    unfold V v strip
    rw [max_eq_left (show 0 ≤ s-(d-l) by linarith),max_eq_left (sub_nonneg.mpr hd)]
    ring
  have h₂ : alive R s δ (d+u) ≤ V + v*u := by
    refine (alive_le hs (show 0 ≤ d+u by linarith)).trans ?_
    have h := strip_tangent s δ d (d+u)
    rw [max_eq_left (sub_nonneg.mpr hd)] at h
    unfold V v
    linarith only [h]
  rw [launch,gamble,div_le_iff₀ (by positivity)]
  change _ ≤ (V - δ^2/2) * (l+u)
  by_cases h : δ ≤ l ∧ δ ≤ u
  · have h₃ : δ^2 * (l+u) ≤ 2 * (u*l^2) := by
      have hh := pow_le_pow_left₀ hδ.le h.1 2
      have ht := mul_le_mul h.1 h.2 hδ.le hl.le
      linarith only [mul_le_mul_of_nonneg_left hh hu.le,mul_le_mul_of_nonneg_left ht hl.le]
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hu.le,mul_le_mul_of_nonneg_left h₂ hl.le]
  rcases le_total l u with hlu | hlu
  · have hh := he (lt_of_not_ge (fun h' ↦ h ⟨h',h'.trans hlu⟩))
    have ht : alive R s δ (d-l) ≤ V - v*l - δ^2 := by
      rw [alive,ite_eq_left (Or.inl hh)]
      unfold V v strip
      rw [max_eq_left (sub_nonneg.mpr hd)]
      have heq : d = l := sub_eq_zero.mp hh
      subst d
      linarith only [sq_nonneg l]
    linarith only [mul_le_mul_of_nonneg_left ht hu.le,mul_le_mul_of_nonneg_left h₂ hl.le,
      mul_le_mul_of_nonneg_left hlu (sq_nonneg δ)]
  · have hh := he' (lt_of_not_ge (fun h' ↦ h ⟨h'.trans hlu,h'⟩))
    have ht : alive R s δ (d+u) ≤ V + v*u - δ^2 := by
      rw [alive,ite_eq_left (Or.inr hh)]
      have hv : 0 ≤ v := mul_nonneg (by norm_num) (sub_nonneg.mpr hd)
      have hh' : δ^2 ≤ V := (strip_range hs hd₀).1
      linarith only [hh',mul_nonneg hv hu.le]
    linarith only [mul_le_mul_of_nonneg_left ht hl.le,mul_le_mul_of_nonneg_left h₁ hu.le,
      mul_le_mul_of_nonneg_left hlu (sq_nonneg δ),mul_nonneg hu.le (sq_nonneg l)]

/-- Integrating and telescoping may stop at any deterministic horizon.
V is the expected residual barrier; pᵢ is the strip-visit probability. -/
theorem strip_visits {V p : ℕ → ℝ} {q : ℝ} (hV : ∀ i, 0 ≤ V i)
    (h₀ : V 0 ≤ s^2 + δ^2)
    (h : ∀ i, V (i+1) + q * (δ^2/2) * p i ≤ V i) (n : ℕ) :
    q * (δ^2/2) * (∑ i ∈ range n, p i) ≤ s^2 + δ^2 := by
  have he : V n + q * (δ^2/2) * (∑ i ∈ range n, p i) ≤ V 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add]
      linarith only [ih,h n]
  linarith only [he,hV n,h₀]

#print axioms launch_drop
#print axioms strip_visits
end
end KiwiLean.P5a.Crossing
