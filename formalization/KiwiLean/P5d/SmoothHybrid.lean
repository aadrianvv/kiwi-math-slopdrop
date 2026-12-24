import KiwiLean.P5d.SmoothCharge
import KiwiLean.P5d.ReturnMass

/-! Greedy finite hybridization in either direction. A hybrid edge
cost δ is paid only for the fraction W/q still at risk when q
coordinates are available for the next replacement. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset Real KiwiLean.P5d.Haar
noncomputable section

def tax (δ W : ℝ) (n : ℕ) := exp (∑ j ∈ range n, δ*W/((j:ℝ)+1))

variable {δ W e M : ℝ} {m d : ℕ}

theorem tax_step (δ W : ℝ) (n : ℕ) :
    tax δ W n * (1+δ*W/((n:ℝ)+1)) ≤ tax δ W (n+1) := by
  unfold tax
  rw [sum_range_succ,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (exp_pos _).le

theorem tax_bound (hδ : 0 ≤ δ) (hw : 0 ≤ W) (m : ℕ) :
    tax δ W (2^m) ≤ exp (δ*W*(1+m)) := by
  apply exp_le_exp.mpr
  rw [show (∑ j ∈ range (2^m), δ*W/((j:ℝ)+1)) =
      δ*W * (∑ j ∈ range (2^m), 1/((j:ℝ)+1)) by simp only [mul_sum,mul_one_div]]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ hw)
  simpa only [mul_one] using dyadic_shells (p := fun i ↦ 1/((i:ℝ)+1))
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) m
    (fun i hi _ ↦ div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_add_of_nonneg_right zero_le_one))

variable {I : Type} [Fintype I] [DecidableEq I]
    {F : Coeff m d → ℝ} {g : I → Idx m}

omit [Fintype I] in
theorem Priced.swap (hf : Priced M W F) (hδ : 0 ≤ δ) (hw : 0 ≤ W) (he : 0 ≤ e)
    (hg : Function.Injective g) (P : Finset I → ProbabilityMeasure (Coeff m d))
    (h : ∀ s i, i ∈ s → Edge M δ e (g i) (P s) (P (s.erase i))) (s : Finset I) :
    avg (P ∅) F ≤ tax δ W s.card * (avg (P s) F + s.card*((1+δ)*e)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,hstep⟩ := hf.step (e := e) hδ (P s) (s.image g) (hs.image g)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have hh := hstep _ (h s i hi)
      rw [card_image_of_injective _ hg] at hh
      let n := (s.erase i).card
      have hn : s.card = n+1 := (card_erase_add_one hi).symm
      have hnext := ih (s.erase i) (erase_ssubset hi)
      rw [hn,Nat.cast_succ] at hh ⊢
      let c := 1+δ*W/((n:ℝ)+1)
      let E := (1+δ)*e
      have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
      have hE : 0 ≤ E := by unfold E; positivity
      have hc' : (n:ℝ)*E ≤ c*((n:ℝ)*E) := le_mul_of_one_le_left (by positivity) hc
      have hx : avg (P (s.erase i)) F + (n:ℝ)*E ≤ c * (avg (P s) F + ((n:ℝ)+1)*E) := by
        have h₀ : avg (P (s.erase i)) F ≤ c * avg (P s) F + E := hh
        have h₁ := le_mul_of_one_le_left hE hc
        linarith only [h₀,h₁,hc']
      refine hnext.trans ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tax_step δ W n)
        (add_nonneg (hf.toTest.avg_nonneg _) (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [tax]

private theorem swap_compl {J : Type} [Fintype J] [DecidableEq J]
    (s : Finset J) (i : J) :
    (s.erase i)ᶜ = insert i sᶜ := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

theorem Priced.hybrid (hf : Priced M W F) (hδ : 0 ≤ δ) (hw : 0 ≤ W) (he : 0 ≤ e)
    (hg : Function.Injective g) (P : Finset I → ProbabilityMeasure (Coeff m d))
    (h : ∀ s i, i ∈ s → Edge M δ e (g i) (P s) (P (s.erase i))) :
    Near (tax δ W (Fintype.card I)) (Fintype.card I*((1+δ)*e))
      (avg (P univ) F) (avg (P ∅) F) := by
  have hh (s : Finset I) (i : I) (hi : i ∈ s) :
      Edge M δ e (g i) (P sᶜ) (P (s.erase i)ᶜ) := by
    rw [swap_compl s i]
    have hn : i ∉ sᶜ := fun h' ↦ (mem_compl.mp h') hi
    have hu := (h (insert i sᶜ) i (mem_insert_self _ _)).symm
    rwa [erase_insert hn] at hu
  constructor
  · simpa only [compl_empty,compl_univ,card_univ] using
      hf.swap hδ hw he hg (fun s ↦ P sᶜ) hh univ
  · simpa only [card_univ] using hf.swap hδ hw he hg P h univ

#print axioms tax_bound
#print axioms Priced.hybrid
end
end KiwiLean.P5d.Hybrid
