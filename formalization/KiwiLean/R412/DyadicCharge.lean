import KiwiLean.R412.BucketUnion

/-!
# R412 §7: dyadic charge to previous and auxiliary vertices

The observable ball-density test suffices to sum the private-coordinate
factors. In each annulus the factor loses its inverse distance against
linear weight growth. This works for a pseudometric, including repeated
points and arbitrary many zero-distance ties.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples
open PrivateGrid

variable {X : Type*} [Fintype X] (w : X → ℝ) (d : X → X → ℝ) {K R B : ℝ}

/-- The local density test, in the unnormalized form R·mass ≤ t·B. -/
def BallBound (R B : ℝ) : Prop :=
  ∀ c t, R ≤ t → R * (∑ x with d x c ≤ t, w x) ≤ t*B

def charge (K R : ℝ) (c : X) (t : ℝ) :=
  ∑ x with d x c ≤ t, w x * factor K R (d x c)

theorem annulus (hK : 0 ≤ K) (hR : 0 < R) (hw : ∀ x, 0 ≤ w x)
    (hb : BallBound w d R B) (c : X) (t : ℝ) (ht : R ≤ t) :
    charge w d K R c (2*t) ≤ charge w d K R c t + 80*K*B := by
  have ht' := hR.trans_le ht
  have hamt := hb c (2*t) (by linarith)
  apply le_of_mul_le_mul_left _ ht'
  rw [mul_add]
  calc
    _ ≤ t * charge w d K R c t + (40*K*R)*(∑ x with d x c ≤ 2*t, w x) := by
      unfold charge
      simp only [sum_filter,mul_sum,← sum_add_distrib]
      refine sum_le_sum ?_
      intro x _
      by_cases hh : d x c ≤ t
      · rw [ite_eq_left (show d x c ≤ 2*t by linarith),ite_eq_left hh,
          ite_eq_left (show d x c ≤ 2*t by linarith)]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw x))
      rw [ite_eq_right hh,mul_zero,zero_add]
      by_cases hh' : d x c ≤ 2*t
      · rw [ite_eq_left hh',ite_eq_left hh']
        have hd := ht'.trans (lt_of_not_ge hh)
        have hfac : factor K R (d x c) ≤ 40*K*R/d x c := by
          rw [factor,ite_eq_left hd]
          exact min_le_right _ _
        have hh₁ := mul_le_mul_of_nonneg_left (le_of_not_ge hh) (factor_nonneg (a := d x c) hK hR.le)
        have hh₂ := (le_div_iff₀ hd).mp hfac
        have h : t * factor K R (d x c) ≤ 40*K*R := by linarith
        linarith [mul_le_mul_of_nonneg_right h (hw x)]
      · simp [hh']
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hamt hK]

theorem center_charge (hK : 0 ≤ K) (hR : 0 < R) (hw : ∀ x, 0 ≤ w x)
    (hb : BallBound w d R B) (c : X) (l : ℕ) :
    charge w d K R c (2^l * R) ≤ (1+80*K*l)*B := by
  induction l with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    have h₁ := le_of_mul_le_mul_left (hb c R le_rfl) hR
    exact le_trans (sum_le_sum (fun x _ => mul_le_of_le_one_right (hw x) factor_le_one)) h₁
  | succ l ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    have h₂ : R ≤ (2:ℝ)^l * R := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    linarith [annulus w d hK hR hw hb c _ h₂]

/-- Distance to earlier vertices together with *all* auxiliary vertices. -/
def nearest (aux S : Finset X) (x : X) :=
  if h : (S ∪ aux).Nonempty then ((S ∪ aux).image (d x)).min' (h.image _) else 0

omit [Fintype X] in
theorem nearest_mem (aux S : Finset X) (h : S.Nonempty) (x : X) :
    ∃ c ∈ S ∪ aux, d x c = nearest d aux S x := by
  have hs : (S ∪ aux).Nonempty := h.mono subset_union_left
  rw [nearest,dite_eq_left hs]
  exact mem_image.mp (min'_mem _ _)

theorem growth_of_balls (hK : 0 ≤ K) (hR : 0 < R) (hB : 0 ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hb : BallBound w d R B)
    (l : ℕ) (hd : ∀ x c, d x c ≤ 2^l * R) (aux : Finset X) (n : ℕ) :
    Growth w (fun S x => factor K R (nearest d aux S x)) n
      (((n:ℝ) + aux.card) * ((1+80*K*l)*B)) := by
  intro S hs hn
  calc
    _ ≤ ∑ x, ∑ c ∈ S ∪ aux, w x * factor K R (d x c) := by
      refine sum_le_sum ?_
      intro x _
      obtain ⟨c,hc,he⟩ := nearest_mem d aux S hs x
      change w x * factor K R (nearest d aux S x) ≤ _
      rw [← he]
      exact single_le_sum (fun _ _ => mul_nonneg (hw x) (factor_nonneg hK hR.le)) hc
    _ ≤ ∑ _c ∈ S ∪ aux, ((1+80*K*l)*B) := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro c _
      simpa only [charge,hd,filter_true] using center_charge w d hK hR hw hb c l
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard := card_union_le S aux
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.trans (Nat.add_le_add_right hn _))
        (by positivity)

end KiwiLean.R412.Tuples
