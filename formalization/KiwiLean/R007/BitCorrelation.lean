import KiwiLean.R007.TailAccepted

/-! # Harris correlation inside each orbit of unordered pairs of counts

Here the preferred orientation of a swap depends on its site. In
particular the slope test costs at most a factor two even after imposing
the weighted ballot and the exact area constraint.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {d : ℕ}

theorem bit_correlation (r : Fin d → Bool → ℤ) (f g : (Fin d → Bool) → ℝ)
    (hf : ∀ b c, (∀ i, r i (b i) ≤ r i (c i)) → f b ≤ f c)
    (hg : ∀ b c, (∀ i, r i (b i) ≤ r i (c i)) → g b ≤ g c) :
    (∑ b, f b)*(∑ b, g b) ≤ (2:ℝ)^d * ∑ b, f b*g b := by
  induction d with
  | zero => simp
  | succ d ih =>
    let U (a : Bool) (x : Fin d → Bool) := (splitBits d).symm (a,x)
    let L (h : (Fin (d+1) → Bool) → ℝ) (a : Bool) := ∑ x, h (U a x)
    have he (h : (Fin (d+1) → Bool) → ℝ) : ∑ b, h b = L h true + L h false := by
      rw [←(splitBits d).symm.sum_comp h,Fintype.sum_prod_type,Fintype.sum_bool]
    have hc (a : Bool) : L f a * L g a ≤ (2:ℝ)^d * L (fun x => f x * g x) a := by
      apply ih (fun i => r i.succ) (fun x => f (U a x)) (fun x => g (U a x))
      · intro x y h
        apply hf
        intro i
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h j
      · intro x y h
        apply hg
        intro i
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h j
    have ho (a b : Bool) (hab : r 0 a ≤ r 0 b) :
        0 ≤ (L f b-L f a)*(L g b-L g a) := by
      have hh (x : Fin d → Bool) (i : Fin (d+1)) :
          r i (U a x i) ≤ r i (U b x i) := by
        cases i using Fin.cases with
        | zero => exact hab
        | succ j => exact le_rfl
      exact mul_nonneg (sub_nonneg.mpr (sum_le_sum (fun x _ => hf _ _ (hh x))))
        (sub_nonneg.mpr (sum_le_sum (fun x _ => hg _ _ (hh x))))
    rw [he f,he g,he (fun x => f x*g x),pow_succ]
    rcases le_total (r 0 false) (r 0 true) with h|h
    · nlinarith only [hc true,hc false,ho false true h]
    nlinarith only [hc true,hc false,ho true false h]

def tiltSum (v : ArrayPair d) := ∑ i, ((v.2 i:ℤ)-v.1 i)
def upBits (v : ArrayPair d) (b : Fin d → Bool) := 0 ≤ tiltSum (spin b v)

theorem slope_count (v : ArrayPair d) :
    (2:ℝ)^d ≤ 2 * ∑ b, yes (upBits v b) := by
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    ⟨fun b i => !(b i),fun b i => !(b i),by intro b; funext i; simp,by intro b; funext i; simp⟩
  have hh (b : Fin d → Bool) : tiltSum (spin (e b) v) = -tiltSum (spin b v) := by
    unfold tiltSum
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases h : b i <;> simp [spin,spins,e,h]
  rw [two_mul]
  have hi : ∑ _ : Fin d → Bool, (1:ℝ) = 2^d := by simp
  rw [←hi]
  conv_rhs => lhs; rw [←e.sum_comp (fun b => yes (upBits v b))]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro b _
  rcases le_total 0 (tiltSum (spin b v)) with h|h
  · exact le_add_of_nonneg_of_le (yes_nonneg _) (yes_true (show upBits v b from h)).ge
  exact le_add_of_le_of_nonneg (yes_true (show upBits v (e b) from
    by unfold upBits; rw [hh]; exact neg_nonneg.mpr h)).ge (yes_nonneg _)

#print axioms bit_correlation
#print axioms slope_count
end KiwiLean.R007.Switch.Low
