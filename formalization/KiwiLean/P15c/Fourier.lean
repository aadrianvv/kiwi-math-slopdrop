import KiwiLean.P15c.FourierKernel

/-! Projection onto a fixed sum of digit positions, as in §4. -/

namespace KiwiLean.P15c
open Finset
open scoped ComplexConjugate

namespace Fourier
noncomputable section

/-- Extract one coefficient by averaging on a sufficiently large circle of roots of unity. -/
private lemma extract {X : Type*} (T : Finset X) (w : X → ℕ) (f : X → ℝ)
    {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {m : ℕ} (hm : m < N)
    (hw : ∀ a ∈ T, w a < N) :
    (N : ℝ) * |∑ a ∈ T with w a = m, f a| ≤
      ∑ t ∈ range N, ‖∑ a ∈ T, (f a : ℂ) * (ζ ^ t) ^ w a‖ := by
  let g (t : ℕ) := (∑ a ∈ T, (f a : ℂ) * (ζ ^ t) ^ w a) * conj ((ζ ^ t) ^ m)
  have he : ∑ t ∈ range N, g t = (N : ℂ) * ((∑ a ∈ T with w a = m, f a : ℝ) : ℂ) := by
    unfold g
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm, Complex.ofReal_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum, orthogonal hζ (hw a ha) hm]
    split <;> simp [mul_comm]
  have h := norm_sum_le (range N) g
  rw [he, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
  have hn := hζ.norm'_eq_one (by omega)
  simpa [g, norm_mul, norm_pow, hn] using h

lemma coefficient {X : Type*} (T : Finset X) (w : X → ℕ) (f : X → ℝ)
    {s h : ℕ} (hs : 2 ≤ s) (hh : 0 < h) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ a ∈ T, (f a : ℂ) * z ^ w a‖ ≤ D * peak h z ^ s)
    (m : ℕ) :
    |∑ a ∈ T with w a = m, f a| ≤ 16 * D * (h : ℝ) ^ (s-1) := by
  let N := T.sup w + m + 2*h + 1
  have hN : 0 < N := by unfold N; omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
    ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have hw (a : X) (ha : a ∈ T) : w a < N := by
    have := le_sup (f := w) ha
    unfold N
    omega
  have he := extract T w f hζ (m := m) (by unfold N; omega) hw
  have hn := hζ.norm'_eq_one hN.ne'
  have hu := sum_le_sum (s := range N) fun t _ => hf (ζ ^ t) (by rw [norm_pow, hn, one_pow])
  rw [← mul_sum] at hu
  have hm := mul_le_mul_of_nonneg_left (peak_moment hζ hh (by unfold N; omega) hs) hD
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hN)
  exact (he.trans (hu.trans hm)).trans_eq (by ring)

variable {s : ℕ} (J G : Fin s → Finset ℕ) (h : ℕ)

def window (j : Fin s) (r : ℕ) := (J j).filter fun a => r ≤ a ∧ a < r + h

def segment (a : Fin s → ℕ) (j : Fin s) := Icc (a j + 1 - h) (a j)

def weight (z : ℂ) (j : Fin s) (r : ℕ) : ℂ := ∑ a ∈ window J h j r, z ^ a

lemma expand (A : (Fin s → ℕ) → ℝ) (z : ℂ)
    (hG : ∀ j, ∀ a ∈ J j, Icc (a + 1 - h) a ⊆ G j) :
    (∑ r ∈ Fintype.piFinset G, (A r : ℂ) * ∏ j, weight J h z j (r j)) =
      ∑ a ∈ Fintype.piFinset J,
        ((∑ r ∈ Fintype.piFinset (segment h a), A r : ℝ) : ℂ) * z ^ (∑ j, a j) := by
  classical
  have hw (r : Fin s → ℕ) :
      Fintype.piFinset (fun j => window J h j (r j)) =
        (Fintype.piFinset J).filter (fun a => r ∈ Fintype.piFinset (segment h a)) := by
    ext a
    simp only [Fintype.mem_piFinset, window, mem_filter, segment, mem_Icc]
    constructor
    · intro ha
      exact ⟨fun j => (ha j).1, fun j => by have := (ha j).2; omega⟩
    · rintro ⟨ha, hr⟩ j
      exact ⟨ha j, by have := hr j; omega⟩
  have hprod (r : Fin s → ℕ) :
      ∏ j, weight J h z j (r j) =
        ∑ a ∈ Fintype.piFinset J, if r ∈ Fintype.piFinset (segment h a)
        then z ^ (∑ j, a j) else 0 := by
    unfold weight
    rw [prod_univ_sum (fun j => window J h j (r j)) (fun _ x => z ^ x), hw, sum_filter]
    simp_rw [prod_pow_eq_pow_sum]
  simp_rw [hprod, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hs : (Fintype.piFinset G).filter (fun r => r ∈ Fintype.piFinset (segment h a)) =
      Fintype.piFinset (segment h a) := by
    rw [filter_mem_eq_inter, inter_eq_right]
    intro r hr
    exact Fintype.mem_piFinset.mpr fun j =>
      hG j _ (Fintype.mem_piFinset.mp ha j) (Fintype.mem_piFinset.mp hr j)
  rw [← sum_filter, hs, Complex.ofReal_sum, sum_mul]

end
end Fourier

open Fourier

/-- Removing the endpoints whose last h positions meet a marked digit
leaves a set convex inside every interval of length h. -/
lemma unmarked_convex {G : Finset ℕ} {h a b x : ℕ} (ha : Icc (a + 1 - h) a ⊆ G)
    (hb : Icc (b + 1 - h) b ⊆ G) (hab : b < a + h) (hax : a ≤ x) (hxb : x ≤ b) :
    Icc (x + 1 - h) x ⊆ G := by
  intro y hy
  rw [mem_Icc] at hy
  by_cases hya : y ≤ a
  · exact ha (mem_Icc.mpr (by omega))
  · exact hb (mem_Icc.mpr (by omega))

variable {s h : ℕ} {G J : Fin s → Finset ℕ} {A : (Fin s → ℕ) → ℝ} {D : ℝ}

/-- The fixed-sum estimate in §4 from the multilinear estimate (3).
The inner rectangle is the product of the h positions ending at each aⱼ. -/
theorem fourier_bound (hs : 2 ≤ s) (hh : 0 < h) (hD : 0 ≤ D)
    (hG : ∀ j, ∀ a ∈ J j, Icc (a + 1 - h) a ⊆ G j)
    (hJ : ∀ j, ∀ a ∈ J j, ∀ b ∈ J j, b < a + h → ∀ x, a ≤ x → x ≤ b → x ∈ J j)
    (hA : ∀ (z : Fin s → ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ j, ∀ r ∈ G j, ‖z j r‖ ≤ B) →
      ‖∑ r ∈ Fintype.piFinset G, (A r : ℂ) * ∏ j, z j (r j)‖ ≤ D * B ^ s)
    (m : ℕ) :
    |∑ a ∈ Fintype.piFinset J with (∑ j, a j) = m,
      ∑ r ∈ Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j)), A r| ≤
        16 * D * (h : ℝ) ^ (s-1) := by
  refine coefficient (Fintype.piFinset J) (fun a => ∑ j, a j)
    (fun a => ∑ r ∈ Fintype.piFinset (segment h a), A r) hs hh hD ?_ m
  intro z hz
  rw [← expand J G h A z hG]
  refine hA _ _ (peak_nonneg z h) fun j r _ => ?_
  apply interval_le (r := r) hz (fun _ ha => (mem_filter.mp ha).2)
  intro a ha b hb x hax hxb
  obtain ⟨ha, har, ha'⟩ := mem_filter.mp ha
  obtain ⟨hb, hbr, hb'⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hJ j a ha b hb (by omega) x hax hxb, by omega⟩

/-- Combine the common sign at a critical prefix with Fourier projection.
Here D is the constant in (3), including any loss in passing to complex weights. -/
theorem fourier_card (hs : 2 ≤ s) (hh : 0 < h) (hD : 0 ≤ D)
    (hG : ∀ j, ∀ a ∈ J j, Icc (a + 1 - h) a ⊆ G j)
    (hJ : ∀ j, ∀ a ∈ J j, ∀ b ∈ J j, b < a + h → ∀ x, a ≤ x → x ≤ b → x ∈ J j)
    (hA : ∀ (z : Fin s → ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ j, ∀ r ∈ G j, ‖z j r‖ ≤ B) →
      ‖∑ r ∈ Fintype.piFinset G, (A r : ℂ) * ∏ j, z j (r j)‖ ≤ D * B ^ s)
    (m : ℕ)
    (hsign : ∀ a ∈ Fintype.piFinset J, (∑ j, a j) = m →
      1 / 2 ≤ (-1 : ℝ) ^ s * ∑ r ∈ Fintype.piFinset (fun j => Icc (a j + 1 - h) (a j)), A r) :
    (#{a ∈ Fintype.piFinset J | (∑ j, a j) = m} : ℝ) ≤
      32 * D * (h : ℝ) ^ (s-1) := by
  have hb := fourier_bound hs hh hD hG hJ hA m
  have hl := sum_le_sum (s := {a ∈ Fintype.piFinset J | (∑ j, a j) = m})
    fun a ha => hsign a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hl
  have ht := hl.trans (le_abs_self _)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at ht
  linarith only [ht.trans hb]

end KiwiLean.P15c
