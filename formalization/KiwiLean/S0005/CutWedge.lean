import KiwiLean.S0005.CutAvoid

/-! S0005. The approach to the constructed cut lies in a fixed
wedge strictly narrower than a half-plane. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable {P : Plan} {p : ℝ → ℂ} {t u : ℝ} {n : ℕ}

private theorem height_bound (hp : Continuous p) (h : P.sync (L p t) (Rgt p t))
    (hu : u ∈ Icc (P.R (n+1)) (P.R n)) : |(L p t u).im| ≤ 3 * P.rad n := by
  obtain ⟨i,X,Y,b,_,l,_⟩ := h n
  obtain ⟨s,hs,_,hi⟩ := l.value P hu
  have ai := (h.offsets P hp (n+1)).1.2
  have d := mul_le_mul_of_nonneg_left (b.height s hs) (P.width_pos n).le
  have H := abs_sub_abs_le_abs_sub (L p t u).im (L p t (P.R (n+1))).im
  rw [hi,abs_mul,abs_of_pos (P.width_pos n)] at H
  linarith [P.width_le n,P.rad_shrink n,P.rad_pos (n+1)]

private theorem initial_height (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (hu : u ∈ Icc (P.R 0) t) :
    |(L p t u).im| ≤ 4 := by
  have a : 0 < t-P.R 0 := by linarith [ht.1,P.R_zero]
  have F {s : ℝ} (hs : s ∈ Icc 0 (t-P.R 0)) : |(p s).im - (p 0).im| ≤ 1/10 := by
    obtain ⟨r,hr,e⟩ := piece_value p a hs
    have H := (tube_criterion (piece_cont hp 0 (t-P.R 0)) (show piece 0 (t-P.R 0) p ∈ calm
      from (h 0).1.1) hr).2
    simp only [zero_mul,sub_zero] at H
    rw [←Complex.sub_im,e]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have he : Real.sqrt (t-P.R 0-0) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [ht.2,P.R_zero] : t-P.R 0-0 ≤ 1)).trans_eq Real.sqrt_one
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans H
  have g := F (s:=t-P.R 0) ⟨a.le,le_rfl⟩
  have j := F (s:=t-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have k := ((P.sync_of_trial hp h).offsets P hp 0).1.2
  simp only [L,Complex.sub_im,abs_le] at g j k ⊢
  constructor <;> linarith [P.rad_zero.2]

theorem wedge (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (u : ℝ) (hu : u ∈ Icc 0 t) :
    |(p t - p u).im| ≤ (10*Real.sqrt P.B + 100) * (p t - p u).re := by
  rcases hu.2.eq_or_lt with rfl|e
  · simp
  rw [show p t - p u = L p t (t-u) by simp [L]]
  have a : 0 < t-u := sub_pos.mpr e
  have b : t-u ≤ t := sub_le_self _ hu.1
  rcases le_total (P.R 0) (t-u) with g|g
  · have c := initial_height hp ht h ⟨g,b⟩
    have d := outer_left hp ht h ⟨g,b⟩
    nlinarith [P.large]
  obtain ⟨n,hn⟩ := P.partition ⟨a,g⟩
  have H := P.sync_of_trial hp h
  have G := height_bound hp H hn
  have F := (left_at hp H hn).1
  have r : Real.sqrt P.B * P.rad (n+1) = P.rad n := by
    unfold rad
    rw [← Real.sqrt_mul (Nat.cast_nonneg _),P.R_succ]
  nlinarith [P.rad_pos n,P.rad_pos (n+1),
    mul_le_mul_of_nonneg_left F (Real.sqrt_nonneg P.B)]

end Plan
#print axioms Plan.wedge
end KiwiLean.S0005.Cut
