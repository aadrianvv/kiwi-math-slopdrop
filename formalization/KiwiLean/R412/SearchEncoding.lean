import KiwiLean.R412.AdaptiveSearch

/-!
# R412: the adaptive iterates have bounded rational encodings

Each basic LP answer may use its own denominator. The search needs only
a uniform bound on those denominators, not a simultaneous common one for
all vertices of the polytope. The explicit product bound has polynomial
bit length when the basic answers do.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {m A K L : ℕ} {x y v : Point m}

def Encoded (x : Point m) (K : ℕ) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ K ∧ ∀ i, ∃ z : ℤ, x i * d = z

def denominator (m A : ℕ) := 4096*m*A^2

theorem Encoded.mono (hx : Encoded x K) (h : K ≤ L) : Encoded x L := by
  obtain ⟨d,hd,hd',hw⟩ := hx
  exact ⟨d,hd,hd'.trans h,hw⟩

theorem step_clears (hm : 0 < m) (hA : 0 < A) :
    step m A * denominator m A = 1 := by
  unfold step denominator tolerance
  push_cast
  field_simp
  norm_num

theorem Encoded.update (hx : Encoded x K) (hv : Encoded v L) (hm : 0 < m) (hA : 0 < A) :
    Encoded (move x v (step m A)) (K*(L*denominator m A)) := by
  obtain ⟨d,hd,hK,hx⟩ := hx
  obtain ⟨e,he,hL,hv⟩ := hv
  refine ⟨d*(e*denominator m A),by unfold denominator; positivity,
    Nat.mul_le_mul hK (Nat.mul_le_mul_right _ hL),?_⟩
  intro i
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨w,hw⟩ := hv i
  refine ⟨u*e*denominator m A+w*d-u*e,?_⟩
  unfold move
  push_cast
  calc
    _ = x i*d*e*denominator m A +
          (step m A * denominator m A)*(v i*e*d-x i*d*e) := by ring
    _ = _ := by rw [step_clears hm hA,hu,hw]; ring

theorem Encoded.numerators (hx : Encoded x K) (hb : ∀ i, |x i| ≤ 2) :
    ∃ d : ℕ, 0 < d ∧ d ≤ K ∧ ∀ i, ∃ z : ℤ, |z| ≤ 2*(d:ℤ) ∧ x i * d = z := by
  obtain ⟨d,hd,hd',hh⟩ := hx
  refine ⟨d,hd,hd',?_⟩
  intro i
  obtain ⟨z,hz⟩ := hh i
  have he : |(z:ℚ)| ≤ 2*d := by
    rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d)]
    exact mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg _)
  exact ⟨z,by exact_mod_cast he,hz⟩

variable {lp : Point m → Point m} {fuel : ℕ} {S : Type*}

theorem correct_encoding (hm : 0 < m) (hA : 0 < A) (hL : 0 < L)
    (hlp : ∀ c, Encoded (lp c) L) (hx : Encoded x K) (z : Point m)
    (hh : correct lp A z fuel x = some y) :
    Encoded y (K*(L*denominator m A)^fuel) := by
  have hpos : 0 < L*denominator m A := by unfold denominator; positivity
  induction fuel generalizing K x with
  | zero => simp [correct] at hh
  | succ n ih =>
    rw [correct] at hh
    split at hh
    · rw [pow_succ',← mul_assoc]
      exact ih (hx.update (hlp _) hm hA) hh
    · have he := Option.some.inj hh
      subst y
      exact hx.mono (Nat.le_mul_of_pos_right _ (pow_pos hpos _))

theorem search_encoding (hm : 0 < m) (hA : 0 < A) (hL : 0 < L)
    (hlp : ∀ c, Encoded (lp c) L) (hx : Encoded x K)
    {test : S → Point m → Option (Point m × S)} {s t : S}
    (hh : search lp test A fuel s x = some (t,y)) :
    Encoded y (K*(L*denominator m A)^(fuel * inner m A)) := by
  have hpos : 0 < L*denominator m A := by unfold denominator; positivity
  induction fuel generalizing K x s with
  | zero => simp [search] at hh
  | succ n ih =>
    rw [search] at hh
    split at hh
    · have he := congrArg Prod.snd (Option.some.inj hh)
      change x = y at he
      subst y
      exact hx.mono (Nat.le_mul_of_pos_right _ (pow_pos hpos _))
    split at hh
    · contradiction
    · rename_i b hb
      rw [Nat.succ_mul,add_comm,pow_add,← mul_assoc]
      exact ih (correct_encoding hm hA hL hlp hx _ hb) hh

end KiwiLean.R412.Adaptive
