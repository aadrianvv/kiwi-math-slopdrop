import KiwiLean.R412.LPFaces

/-!
# R412: the exact objective interval and denominator

Scale every linear objective to [1,5]. The same denominator exponent
applies at every recovered face: the active-row proof returns a basic
point of the original system, not just of the enlarged one.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} {m n s B : ℕ} {P : System ι m} {x c : Point m}

def value (s : ℕ) (c x : Point m) := 3 + dot c x / 2^(s+m)
def unscale (m s : ℕ) (q : ℚ) := (q-3) * 2^(s+m)

def valueBits (m n s : ℕ) := s*m + vertexBits m n s + (s+m)

lemma unscale_value (s : ℕ) (c x : Point m) :
    unscale m s (value s c x) = dot c x := by
  unfold unscale value
  field_simp
  ring

lemma value_le_iff (s : ℕ) (c x : Point m) (q : ℚ) :
    value s c x ≤ q ↔ dot c x ≤ unscale m s q := by
  rw [value,unscale,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]

lemma dot_bound (hc : ∀ i, Short s (c i)) (hx : ∀ i, |x i| ≤ 2) :
    |dot c x| ≤ 2 * 2^(s+m) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, ((2:ℚ)^s * 2) := by
      exact sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hc i).bound (hx i) (abs_nonneg _) (by positivity)
    _ = m * ((2:ℚ)^s * 2) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ 2^m * ((2:ℚ)^s * 2) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma value_bounds (hc : ∀ i, Short s (c i)) (hx : ∀ i, |x i| ≤ 2) :
    1 ≤ value s c x ∧ value s c x ≤ 5 := by
  have he : |dot c x / 2^(s+m)| ≤ 2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℚ)^(s+m)),div_le_iff₀ (by positivity)]
    exact dot_bound hc hx
  unfold value
  constructor <;> linarith [abs_le.mp he]

lemma denominator_of_int {q : ℚ} {d : ℕ} (hd : 0 < d) {z : ℤ}
    (he : q*d = z) : q.den ≤ d := by
  have hh : q = Rat.divInt z (d:ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    exact he
  rw [hh]
  apply Nat.le_of_dvd hd
  exact_mod_cast Rat.den_dvd z d

lemma denominator_sum (hc : ∀ i, Short s (c i)) (hx : Encoded x (2^B)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(s*m+B) ∧ ∃ z : ℤ, dot c x * d = z := by
  let D := ∏ i, (c i).den
  have hD : 0 < D := prod_pos fun i _ => (c i).den_pos
  have hD' : D ≤ 2^(s*m) := by
    rw [pow_mul]
    simpa [D] using prod_le_prod (s := univ) (f := fun i => (c i).den) (g := fun _ => 2^s)
      (fun i _ => (hc i).1)
  obtain ⟨d,hd,hd',hz⟩ := hx
  have he (i : Fin m) : ∃ t : ℤ, c i * D = t := by
    obtain ⟨k,hk⟩ : (c i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(c i).num*k,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using hz
  choose t ht using he
  refine ⟨D*d,Nat.mul_pos hD hd,by rw [pow_add]; exact Nat.mul_le_mul hD' hd',∑ i, t i * z i,?_⟩
  rw [dot,sum_mul,Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul,← ht,← hz,Nat.cast_mul]; ring

lemma value_den (hc : ∀ i, Short s (c i)) (hx : Encoded x (2^vertexBits m n s)) :
    (value s c x).den ≤ 2^valueBits m n s := by
  obtain ⟨d,hd,hd',z,hz⟩ := denominator_sum hc hx
  rw [valueBits,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right (2^(s+m)) hd')
  apply denominator_of_int (by positivity) (z := 3 * d * 2^(s+m) + z)
  unfold value
  push_cast
  rw [← hz]
  field_simp

#print axioms value_den
end KiwiLean.R412.Adaptive.ExactLP
