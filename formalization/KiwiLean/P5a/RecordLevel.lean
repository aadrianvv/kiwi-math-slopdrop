import KiwiLean.P5a.RecordWall

/-! Local eligibility is tested only on the prefix up to the visit.
A completed block is bad with arbitrarily small probability, uniformly
in its remaining deterministic horizon. -/
namespace KiwiLean.P5a.Replay
open Finset Real
open scoped Classical
noncomputable section

def picks (b K : ℕ) (A : ℝ) (w : Word) : Finset ℕ :=
  (used b 0 w).filter (fun i ↦
    w[i]? = some true ∧ ¬ Under K 0 (w.take i) ∧ Safe A (w.take i).reverse)

def stale (b : ℕ) (A : ℝ) (w : Word) : ℝ :=
  ∑ r ∈ range b, bit (hits (UnsafeReturn A r) w)

def LevelBad (b K : ℕ) (A : ℝ) (w : Word) : Prop :=
  b ≤ visits w ∧ 8*(picks b K A w).card < b

def loss (b K : ℕ) (A : ℝ) : ℝ :=
  4/(b:ℝ) + 32*((K:ℝ)+1)/b + 32*exp (-A)

variable {w : Word} {n b i j K : ℕ} {A : ℝ}

theorem stale_mean (n b : ℕ) (A : ℝ) :
    av n (stale b A) ≤ (b:ℝ) * (2*exp (-A)) := by
  unfold stale
  rw [av_sum n _ (fun r w ↦ bit (hits (UnsafeReturn A r) w))]
  exact le_trans (sum_le_sum fun r (_ : r ∈ range b) ↦ unsafe_return n r A) (by simp)

theorem used_return (hi : i ∈ used b 0 w) :
    i < w.length ∧ Return (visits (w.take i)) (w.take i) ∧ visits (w.take i) < b := by
  obtain ⟨hi,hb⟩ := mem_used.mp hi
  obtain ⟨hlen,hz⟩ := mem_indices.mp hi
  exact ⟨hlen,⟨by simpa using hz,rfl⟩,by rwa [visits_eq]⟩

theorem stale_paid (b : ℕ) (A : ℝ) (w : Word) :
    ∑ i ∈ used b 0 w, bit (¬ Safe A (w.take i).reverse) ≤ stale b A w := by
  let f (i : ℕ) := visits (w.take i)
  have hinj : Set.InjOn f ↑(used b 0 w) := by
    intro i hi j hj he
    obtain ⟨hi',hu,_⟩ := used_return hi
    obtain ⟨hj',hv,_⟩ := used_return hj
    exact (return_free (f i)).unique hi'.le hj'.le hu (he.symm ▸ hv)
  have hsub : (used b 0 w).image f ⊆ range b := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (used_return hi).2.2
  unfold stale
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ bit_nonneg _))
  rw [sum_image hinj]
  apply sum_le_sum
  intro i hi
  by_cases hu : ¬ Safe A (w.take i).reverse
  · have hh : hits (UnsafeReturn A (f i)) w :=
      ⟨_,_,List.take_append_drop _ _,⟨(used_return hi).2.1,hu⟩,trivial⟩
    rw [bit_yes hh,bit_yes hu]
  · rw [bit_no hu]
    exact bit_nonneg _

theorem lost_le (b K : ℕ) (A : ℝ) (w : Word) :
    ((used b 0 w).card:ℝ) + score b 0 w ≤
      2*((picks b K A w).card:ℝ) + 2*blocked K 0 w + 2*stale b A w := by
  have hb : ∑ i ∈ used b 0 w, bit (Under K 0 (w.take i)) ≤ blocked K 0 w := by
    have hs : used b 0 w ⊆ range w.length := fun i hi ↦ mem_range.mpr (used_return hi).1
    unfold blocked
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ bit_nonneg _))
    apply sum_le_sum
    intro i hi
    rw [and_iff_right (mem_indices.mp (mem_used.mp hi).1).2]
  have hp : ∑ i ∈ used b 0 w, bit (i ∈ picks b K A w) = ((picks b K A w).card:ℝ) := by
    have he : (used b 0 w).filter (fun i ↦ i ∈ picks b K A w) = picks b K A w := by
      ext i
      simp [picks]
    calc
      _ = ∑ i ∈ used b 0 w, (if i ∈ picks b K A w then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ picks b K A w <;> simp [h]
      _ = _ := by rw [sum_boole,he]
  have hstep (i : ℕ) (hi : i ∈ used b 0 w) :
      1 + signAt w i ≤ 2*bit (i ∈ picks b K A w) + 2*bit (Under K 0 (w.take i)) +
        2*bit (¬ Safe A (w.take i).reverse) := by
    simp only [picks,mem_filter,hi,true_and,signAt,bit]
    by_cases h₁ : w[i]? = some true <;> by_cases h₂ : Under K 0 (w.take i) <;>
      by_cases h₃ : Safe A (w.take i).reverse <;> norm_num [h₁,h₂,h₃]
  have hh := sum_le_sum hstep
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,
    ← mul_sum,hp,← mul_sum,← mul_sum] at hh
  unfold score
  linarith only [hh,hb,stale_paid b A w]

theorem bad_paid (hb : 0 < b) (K : ℕ) (A : ℝ) (w : Word) :
    bit (LevelBad b K A w) ≤ (4/(b:ℝ)^2) * (score b 0 w)^2 +
      (16/(b:ℝ)) * blocked K 0 w + (16/(b:ℝ)) * stale b A w := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hx : 0 ≤ blocked K 0 w := sum_nonneg fun _ _ ↦ bit_nonneg _
  have hy : 0 ≤ stale b A w := sum_nonneg fun _ _ ↦ bit_nonneg _
  by_cases h : LevelBad b K A w
  · rw [bit_yes h]
    have hu : (used b 0 w).card = b := by rw [used_card,← visits_eq,min_eq_left h.1]
    have hh := lost_le b K A w
    rw [hu] at hh
    have hq : (8:ℝ)*(picks b K A w).card < b := by exact_mod_cast h.2
    by_cases hs : score b 0 w ≤ -(b:ℝ)/2
    · have hsq : (b:ℝ)^2 ≤ 4*(score b 0 w)^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs)
          (show (0:ℝ) ≤ -(score b 0 w) + (b:ℝ)/2 by linarith)]
      have hh' : 1 ≤ (4/(b:ℝ)^2) * (score b 0 w)^2 := by
        rw [div_mul_eq_mul_div,one_le_div (by positivity)]
        exact hsq
      exact hh'.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
        (by positivity))
    · have hh' : 1 ≤ 16/(b:ℝ) * (blocked K 0 w + stale b A w) := by
        rw [div_mul_eq_mul_div,one_le_div hb']
        linarith only [hh,hq,hs]
      rw [mul_add] at hh'
      linarith only [hh',show 0 ≤ (4/(b:ℝ)^2) * (score b 0 w)^2 by positivity]
  · rw [bit_no h]; positivity

theorem bad_level (n : ℕ) (hb : 0 < b) (K : ℕ) (A : ℝ) :
    prob n (LevelBad b K A) ≤ loss b K A := by
  have hh := av_le (n := n) (f := fun w ↦ bit (LevelBad b K A w))
    (g := fun w ↦ (4/(b:ℝ)^2) * (score b 0 w)^2 + (16/(b:ℝ)) * blocked K 0 w +
      (16/(b:ℝ)) * stale b A w) (fun w _ ↦ bad_paid hb K A w)
  rw [av_add,av_add,av_mul,av_mul,av_mul] at hh
  refine hh.trans ?_
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (score_variance n b 0) (by positivity))
    (mul_le_mul_of_nonneg_left (blocked_start K n) (by positivity)))
    (mul_le_mul_of_nonneg_left (stale_mean n b A) (by positivity))) ?_
  unfold loss
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  exact le_of_eq (by field_simp; ring)

#print axioms bad_level
end
end KiwiLean.P5a.Replay
