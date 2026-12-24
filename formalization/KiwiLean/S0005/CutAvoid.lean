import KiwiLean.S0005.CutTracks

/-! S0005. Separation of the two arcs at all times. Coarser left
scales dominate a right excursion horizontally. Finer ones are
separated vertically. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable {P : Plan} {p : ℝ → ℂ} {t u v : ℝ} {n : ℕ}

private theorem calm_bound (hp : Continuous p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : p ∈ occurs coord a b calm) (hu : u ∈ Icc a b) :
    |(p u).re - (p a).re| ≤ 1/10 := by
  obtain ⟨s,hs,e⟩ := piece_value p hab hu
  have H := tube_criterion (piece_cont hp a b) (show piece a b p ∈ calm from h) hs
  simp only [zero_mul,sub_zero] at H
  rw [←Complex.sub_re,e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : Real.sqrt (b-a) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show b-a ≤ 1 by linarith)
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans H.1

theorem outer_left (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (hu : u ∈ Icc (P.R 0) t) :
    1/10 ≤ (L p t u).re := by
  have h1 := (P.sync_of_trial hp h).offsets P hp 0
  have H := fun {x} (hx : x ∈ Icc 0 (t-P.R 0)) =>
    calm_bound hp le_rfl (by linarith [ht.1,P.R_zero]) (by linarith [ht.2,P.R_zero])
      (h 0).1.1 hx
  have a := H (x:=t-P.R 0) ⟨P.before ht _,le_rfl⟩
  have b := H (x:=t-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have c := h1.1.1
  simp only [L,Complex.sub_re,abs_le] at a b c ⊢
  linarith [P.rad_zero.1]

theorem outer_right (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (hv : v ∈ Icc (P.R 0) (3/4-t)) :
    1/5 ≤ (Rgt p t v).re := by
  have c := ((P.sync_of_trial hp h).offsets P hp 0).2.1
  have a := calm_bound hp (by linarith [ht.1,P.R_zero])
    (by linarith [ht.2,P.R_zero]) (by norm_num) (h 0).1.2
    (u:=t+v) ⟨by linarith [hv.1],by linarith [hv.2]⟩
  simp only [Rgt,Complex.sub_re,abs_le] at a c ⊢
  linarith [P.rad_zero.1]

theorem left_at (hp : Continuous p) (h : P.sync (L p t) (Rgt p t))
    (hu : u ∈ Icc (P.R (n+1)) (P.R n)) :
    P.rad (n+1)/2 ≤ (L p t u).re ∧ -3*P.rad n ≤ (L p t u).im := by
  obtain ⟨i,X,Y,b,_,l,_⟩ := h n
  obtain ⟨s,hs,hr,hi⟩ := l.value P hu
  obtain ⟨ar,ai⟩ := (h.offsets P hp (n+1)).1
  rw [abs_le] at ai
  have c := mul_le_mul_of_nonneg_left (b.positive _ hs) (P.width_pos n).le
  have d := mul_le_mul_of_nonneg_left (abs_le.mp (b.height _ hs)).1 (P.width_pos n).le
  rw [mul_neg] at c d
  constructor
  · linarith [P.eps_width n,P.rad_pos (n+1)]
  · linarith [P.width_le n,P.rad_shrink n,P.rad_pos (n+1)]

theorem left_pos (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (hu : u ∈ Ioc 0 t) : 0 < (L p t u).re := by
  rcases le_total (P.R 0) u with e|e
  · exact lt_of_lt_of_le (by norm_num) (outer_left hp ht h ⟨e,hu.2⟩)
  obtain ⟨n,hn⟩ := P.partition ⟨hu.1,e⟩
  exact lt_of_lt_of_le (by have := P.rad_pos (n+1); positivity)
    (left_at hp (P.sync_of_trial hp h) hn).1

private theorem left_alt (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n) (hu : u ∈ Icc 0 t) (n : ℕ)
    (i : Fin P.n) {X : Curve} (b : LeftShape X P.ε (P.r i))
    (l : P.jump n (L p t) X) :
    2.5 * (P.width n * P.r i) ≤ (L p t u).re ∨ -4 * (P.width n * P.r i) ≤ (L p t u).im := by
  have H := P.sync_of_trial hp h
  have a := P.dip_scale n i
  have c := P.dip_small n i
  have p' := P.rad_pos (n+1)
  rcases hu.1.eq_or_lt with rfl|e
  · right
    simp only [L,sub_zero,sub_self,Complex.zero_im]
    linarith
  rcases le_total (P.R 0) u with g|g
  · left
    linarith [outer_left hp ht h ⟨g,hu.2⟩,P.rad_anti (Nat.zero_le n),P.rad_zero.2]
  obtain ⟨k,hk⟩ := P.partition ⟨e,g⟩
  obtain ⟨x,y⟩ := left_at hp H hk
  rcases lt_trichotomy k n with h'|rfl|h'
  · left
    linarith [P.rad_anti (show k+1 ≤ n from h'),P.rad_pos n]
  · obtain ⟨s,hs,hr,hi⟩ := l.value P hk
    obtain ⟨ar,ai⟩ := (H.offsets P hp (k+1)).1
    rw [abs_le] at ai
    rcases b.either s hs with he|he
    · left
      linarith [mul_le_mul_of_nonneg_left he (P.width_pos k).le]
    right
    linarith [mul_le_mul_of_nonneg_left he (P.width_pos k).le]
  right
  linarith [P.rad_anti (show n+1 ≤ k from h')]

theorem avoid (hp : Continuous p) (ht : t ∈ central)
    (h : ∀ n : ℕ, p ∈ P.trial coord t n)
    (hu : u ∈ Icc 0 t) (hv : v ∈ Ioc 0 (3/4-t)) : L p t u + Rgt p t v ≠ 0 := by
  intro he
  have re := congrArg Complex.re he
  have im := congrArg Complex.im he
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at re im
  have x : 0 ≤ (L p t u).re := by
    rcases hu.1.eq_or_lt with rfl|e
    · simp [L]
    exact (left_pos hp ht h ⟨e,hu.2⟩).le
  rcases le_total (P.R 0) v with g|g
  · linarith [outer_right hp ht h ⟨g,hv.2⟩]
  obtain ⟨n,hn⟩ := P.partition ⟨hv.1,g⟩
  have H := P.sync_of_trial hp h
  obtain ⟨i,X,Y,a,b,l,r⟩ := H n
  obtain ⟨s,hs,hr,hi⟩ := r.value P hn
  obtain ⟨ar,ai⟩ := (H.offsets P hp (n+1)).2
  rw [abs_le] at ai
  have u' := P.rad_pos (n+1)
  rcases b.either s hs with e|⟨e,f⟩
  · linarith [P.eps_width n,mul_le_mul_of_nonneg_left e (P.width_pos n).le]
  have k := P.dip_scale n i
  rcases left_alt hp ht h hu n i a l with d|d
  · linarith [mul_le_mul_of_nonneg_left e (P.width_pos n).le]
  · linarith [mul_le_mul_of_nonneg_left f (P.width_pos n).le]

end Plan
#print axioms Plan.avoid
end KiwiLean.S0005.Cut
