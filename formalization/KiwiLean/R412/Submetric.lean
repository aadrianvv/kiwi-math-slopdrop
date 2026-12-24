import KiwiLean.R412.Subarcs

/-!
# R412: the same path metric after subdivision

It suffices to check endpoint identifications and one elementary
journey over each old interval. No infimum comparison between
different spaces is needed: the refined host has exactly the
same underlying metric space as the original.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

variable {I U N : Type*}

namespace Subarcs

variable {w : E → ℝ} (A : Subarcs w I)

def Crosses (P : E → ℝ → Y) (e : E) (a b : ℝ) :=
  ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
    Journey A.length (A.atPos P) (P e s) (P e t) |s-t|

omit [MetricSpace Y] in
theorem crosses (P : E → ℝ → Y) (i : I) :
    A.Crosses P (A.edge i) (A.offset i) (A.offset i + A.length i) := by
  intro s hs t ht
  have pos (u : ℝ) (hu : u ∈ Set.Icc (A.offset i) (A.offset i + A.length i)) :
      u - A.offset i ∈ Set.Icc 0 (A.length i) :=
    ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩
  have hh : Journey A.length (A.atPos P)
      (A.atPos P i (s-A.offset i)) (A.atPos P i (t-A.offset i))
      |s-A.offset i-(t-A.offset i)| := .step _ _ _ (pos s hs) (pos t ht)
  simpa only [atPos,add_comm (A.offset i),sub_add_cancel,sub_sub_sub_cancel_right] using hh

variable {A} {P : E → ℝ → Y} {a b c : ℝ} {e : E}

omit [MetricSpace Y] in
theorem Crosses.join (h : A.Crosses P e a b) (k : A.Crosses P e b c)
    (hab : a ≤ b) (hbc : b ≤ c) : A.Crosses P e a c := by
  intro s hs t ht
  have go {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc b c) :
      Journey A.length (A.atPos P) (P e x) (P e y) |x-y| := by
    have hh := (h x hx b ⟨hab,le_rfl⟩).join (k b ⟨le_rfl,hbc⟩ y hy)
    rwa [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hy.1),
      show -(x-b)+ -(b-y) = |x-y| by
        rw [abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]; ring] at hh
  rcases le_total s b with hs'|hs' <;> rcases le_total t b with ht'|ht'
  · exact h _ ⟨hs.1,hs'⟩ _ ⟨ht.1,ht'⟩
  · exact go ⟨hs.1,hs'⟩ ⟨ht',ht.2⟩
  · rw [abs_sub_comm]
    exact (go ⟨ht.1,ht'⟩ ⟨hs',hs.2⟩).flip
  exact k _ ⟨hs',hs.2⟩ _ ⟨ht',ht.2⟩

omit [MetricSpace Y] in
theorem simulate (hs : ∀ e, A.Crosses P e 0 (w e))
    {x y : Y} {d : ℝ} (h : Journey w P x y d) :
    Journey A.length (A.atPos P) x y d := by
  induction h with
  | stay => exact .stay _
  | step g s t hu hv => exact hs g s hu t hv
  | join _ _ ih ih' => exact .join ih ih'

variable {O : Host Y E} {H : Diagram V E} {K : Diagram N I} {p : V → Y}
  (A : Subarcs O.length I) (B : H.Intrinsic O p) (j : V → N)

include B in
theorem aligned
    (ho : ∀ i, ∀ s ∈ Set.Icc 0 (A.length i), ∀ k, ∀ t ∈ Set.Icc 0 (A.length k),
      A.edge i = A.edge k → A.offset i + s = A.offset k + t →
      (i = k ∧ s = t) ∨ ∃ u, K.Tip A.length i s u ∧ K.Tip A.length k t u)
    (ht : ∀ i, ∀ s ∈ Set.Icc 0 (A.length i), ∀ u,
      H.Tip O.length (A.edge i) (A.offset i + s) u → K.Tip A.length i s (j u)) :
    K.Aligned A.length (A.atPos O.atPos) := by
  intro i s hs k t ht' he
  rcases B.aligned _ _ (A.inside hs) _ _ (A.inside ht') he with
    ⟨h₁,h₂⟩|⟨u,h₁,h₂⟩
  · exact ho _ _ hs _ _ ht' h₁ h₂
  exact .inr ⟨j u,ht _ _ hs _ h₁,ht _ _ ht' _ h₂⟩

include B in
theorem refine_host [Fintype I] (q : N → Y)
    (h₁ : ∀ i, A.atPos O.atPos i 0 = q (K.src i))
    (h₂ : ∀ i, A.atPos O.atPos i (A.length i) = q (K.dst i))
    (ha : K.Aligned A.length (A.atPos O.atPos))
    (hs : ∀ e, A.Crosses O.atPos e 0 (O.length e)) :
    ∃ T : Host Y I, T.length = A.length ∧ T.atPos = A.atPos O.atPos ∧ K.Intrinsic T q := by
  have hc := A.covers O.cover
  have hi : ∀ x y, ∀ r > dist x y, ∃ d < r, Journey A.length (A.atPos O.atPos) x y d := by
    intro x y r hr
    obtain ⟨d,hd,h⟩ := B.approx _ _ _ hr
    exact ⟨d,hd,simulate hs h⟩
  have hl (i : I) : LipschitzWith 1 (A.atPos O.atPos i) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    have hh := lipschitzWith_iff_dist_le_mul.mp (O.lip (A.edge i)) (A.offset i+s) (A.offset i+t)
    simpa only [atPos,Real.dist_eq,add_sub_add_left_eq_sub] using hh
  have he (i : I) (s : ℝ) (hu : s ∈ Set.Icc 0 (A.length i))
      (k : I) (t : ℝ) (hv : t ∈ Set.Icc 0 (A.length k)) :
      min (min s (A.length i-s)) |s-t| ≤ dist (A.atPos O.atPos i s) (A.atPos O.atPos k t) := by
    by_contra! h
    obtain ⟨d,hd,hj⟩ := hi _ _ _ h
    exact hd.not_ge (ha.journey hc hj (S := univ)
      (fun e he => (he (mem_univ e)).elim) hu hv rfl rfl).exit
  exact ⟨⟨A.length,A.atPos O.atPos,hl,hc,he⟩,rfl,rfl,⟨fun i => (A.positive i).le,h₁,h₂⟩,
    A.positive,ha,hi⟩

end Subarcs
end KiwiLean.R412.Routing
