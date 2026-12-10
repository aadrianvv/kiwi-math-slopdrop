import KiwiLean.Nill.Wave1_1PolytopeSlice

open Set
namespace KiwiLean.Wave1_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional can be chosen to avoid zero on a finite collection
of nonzero directions. -/
theorem exists_linear_form_nonzero_on_finset (S : Finset E) (hS : ∀ z ∈ S, z ≠ 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ z ∈ S, f z ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z S _ ih =>
    obtain ⟨f,hf⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    by_cases he : f z = 0
    · obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℝ
        (hS z (Finset.mem_insert_self _ _))
      let r (x : E) := |f x| / (2*(|g x|+1))
      obtain ⟨ε,hε,hεS⟩ := small_positive_step S r (fun x hx =>
        div_pos (abs_pos.mpr (hf x hx)) (by positivity))
      refine ⟨f + ε • g,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · change f x + ε*g x ≠ 0
        rw [he,zero_add]
        exact mul_ne_zero hε.ne' hg
      · intro H
        change f x + ε*g x = 0 at H
        have H' : |f x| = ε*|g x| := by
          have HF : f x = -(ε*g x) := by linarith
          rw [HF,abs_neg,abs_mul,abs_of_nonneg hε.le]
        have Hz := (le_div_iff₀ (show 0 < 2*(|g x|+1) by positivity)).mp (hεS x hx)
        rw [H'] at Hz
        nlinarith [mul_nonneg hε.le (abs_nonneg (g x))]
    · exact ⟨f,fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ he) (hf x)⟩

theorem exists_injective_height_finset (S : Finset E) :
    ∃ f : E →ₗ[ℝ] ℝ, Set.InjOn f (S:Set E) := by
  classical
  let D := ((S ×ˢ S).image (fun p : E×E => p.1-p.2)).erase 0
  obtain ⟨f,hf⟩ := exists_linear_form_nonzero_on_finset D (fun z hz => (Finset.mem_erase.mp hz).1)
  refine ⟨f,fun x hx y hy H => ?_⟩
  by_contra hxy
  have hm : x-y ∈ D := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy,
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  exact hf _ hm (by rw [map_sub,H,sub_self])

private theorem exact_tight_along_open_segment {I : Type*}
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {S : Set E} (hS : Convex ℝ S) (hB : ∀ x ∈ S, ∀ i, l i x ≤ b i)
    {y z : E} (hy : y ∈ S) (hz : z ∈ S)
    (hdet : ∀ i, l i y = b i → ∀ x ∈ S, l i x = b i) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let x := (1-t) • y + t • z
    x ∈ S ∧ ∀ i, l i x = b i → ∀ w ∈ S, l i w = b i := by
  intro x
  have h1 : 0 < 1-t := sub_pos.mpr ht.2
  refine ⟨hS hy hz h1.le ht.1.le (by ring),fun i he => ?_⟩
  change l i ((1-t) • y + t • z) = b i at he
  simp only [map_add,map_smul,smul_eq_mul] at he
  have H₁ := hB y hy i
  have H₂ := hB z hz i
  have H : l i y = b i := by
    by_contra hn
    have h' := mul_lt_mul_of_pos_left (lt_of_le_of_ne H₁ hn) h1
    have H' := mul_le_mul_of_nonneg_left H₂ ht.1.le
    nlinarith
  exact hdet i H

/-- Any height strictly between two heights in a convex face is attained
by a point with the face's exact tight inequalities. -/
theorem exactly_tight_point_at_intermediate_height {I : Type*} [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (f : E →ₗ[ℝ] ℝ)
    {S : Set E} (hS : Convex ℝ S) (hB : ∀ x ∈ S, ∀ i, l i x ≤ b i)
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) {c : ℝ} (hlo : f u < c) (hhi : c < f v) :
    ∃ x ∈ S, f x = c ∧ ∀ i, l i x = b i → ∀ w ∈ S, l i w = b i := by
  classical
  obtain ⟨y,hy,hY⟩ := exists_exactly_tight_point l b hS ⟨u,hu⟩ hB Finset.univ
  have hdet (i : I) := hY i (Finset.mem_univ _)
  have route (z : E) (hz : z ∈ S) (ht : f y < c ∧ c < f z ∨ f z < c ∧ c < f y) :
      ∃ x ∈ S, f x = c ∧ ∀ i, l i x = b i → ∀ w ∈ S, l i w = b i := by
    let t := (c-f y)/(f z-f y)
    have hden : f z - f y ≠ 0 := by rcases ht with H | H <;> linarith
    have ht' : t ∈ Ioo 0 1 := by
      rcases ht with H | H
      · have hp : 0 < f z-f y := by linarith [H.1,H.2]
        exact ⟨div_pos (sub_pos.mpr H.1) hp,(div_lt_one hp).mpr (by linarith [H.2])⟩
      · have hp : f z-f y < 0 := by linarith [H.1,H.2]
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr H.2) hp,
          (div_lt_one_of_neg hp).mpr (by linarith [H.1])⟩
    obtain ⟨hx,hX⟩ := exact_tight_along_open_segment l b hS hB hy hz hdet ht'
    refine ⟨(1-t) • y+t • z,hx,?_,hX⟩
    have H : t*(f z-f y) = c-f y := div_mul_cancel₀ _ hden
    simp only [map_add,map_smul,smul_eq_mul]
    linarith
  rcases lt_trichotomy (f y) c with h | h | h
  · exact route v hv (Or.inl ⟨h,hhi⟩)
  · exact ⟨y,hy,h,hdet⟩
  · exact route u hu (Or.inr ⟨hlo,h⟩)

#print axioms exists_injective_height_finset
#print axioms exactly_tight_point_at_intermediate_height
end KiwiLean.Wave1_1
