import KiwiLean.P6b.ExactStarSum
import KiwiLean.P6b.ExactWordTail
import KiwiLean.P6b.ExactStarOrdering

/-! The exact missing-star expression dominates any finite count having
the stated per-size star budgets and the disjoint-pair remainder bound. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

theorem choose_ratio_desc (b t q : ℕ) :
    (b.choose q:ℝ)/(t.choose q:ℝ) = (b.descFactorial q:ℝ)/(t.descFactorial q:ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul]
  exact (mul_div_mul_left _ _ (by positivity : ((q.factorial:ℕ):ℝ) ≠ 0)).symm

def starBudget (d s t q : ℕ) : ℝ :=
  (d.descFactorial (q+1):ℝ) / ((s:ℝ)*(t.descFactorial (q+1):ℝ))

theorem starTotal_le {d s t : ℕ} (h : d ≤ t)
    {A : ℕ → ℝ} (hA : ∀ q < d, A q ≤ starBudget d s t q) :
    ∑ q ∈ range d, A q ≤ (d:ℝ)/((s:ℝ)*((t:ℝ)-d+1)) := by
  calc
    _ ≤ ∑ q ∈ range d, starBudget d s t q :=
      sum_le_sum (fun q hq ↦ hA q (mem_range.mp hq))
    _ = _ := missing_star_gain h _

theorem starTotal_gap {d s t : ℕ} (h : d ≤ t) (hd : 1 < d)
    {A : ℕ → ℝ} (hA : ∀ q < d, A q ≤ starBudget d s t q)
    {M : ℝ} (hgap : A 1 ≤ starBudget d s t 1 -
      2*M/((s:ℝ)*t*((t:ℝ)-1))) :
    (∑ q ∈ range d, A q) + 2*M/((s:ℝ)*t*((t:ℝ)-1)) ≤
      (d:ℝ)/((s:ℝ)*((t:ℝ)-d+1)) := by
  have hmem : 1 ∈ range d := mem_range.mpr hd
  calc
    _ = (∑ q ∈ (range d).erase 1, A q) +
        (A 1+2*M/((s:ℝ)*t*((t:ℝ)-1))) := by
      rw [← add_assoc, sum_erase_add (range d) A hmem]
    _ ≤ (∑ q ∈ (range d).erase 1, starBudget d s t q)+starBudget d s t 1 :=
      add_le_add (sum_le_sum (fun q hq ↦ hA q (mem_range.mp (mem_of_mem_erase hq))))
        (by linarith only [hgap])
    _ = _ := by rw [sum_erase_add (range d) (starBudget d s t) hmem]; exact missing_star_gain h _

theorem exact_star_wins_with_disjoint_pairs
    {d s t n : ℕ} (hd : 1 < d) (hdt : d ≤ t)
    (hs : 0<s) (hsn : s≤n) (htn : t≤n)
    {A : ℕ → ℝ} (hA : ∀ q < d, A q ≤ starBudget d s t q)
    {M C z : ℝ} (hM : 0<M) (hn : C<2*(n:ℝ))
    (hgap : A 1 ≤ starBudget d s t 1 - 2*M/((s:ℝ)*t*((t:ℝ)-1)))
    (hz : z ≤ C*M/(n:ℝ)^4) :
    (∑ q ∈ range d, A q) + z <
      (d:ℝ)/((s:ℝ)*((t:ℝ)-d+1)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht' : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have h := nonstar_strictly_dominated hn' hs' ht'
    (by exact_mod_cast hsn) (by exact_mod_cast htn) hn hM hz
  exact (add_lt_add_right h _).trans_le (starTotal_gap hdt hd hA hgap)

#print axioms exact_star_wins_with_disjoint_pairs
end
end KiwiLean.P6b
