import KiwiLean.Nill.Wave1_1ScaledSimplex

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

private theorem sum_subtype_linear {I : Type*} (S : Finset I) [DecidableEq I]
    (w : I → ℝ) (v : I → Fin d → ℝ) :
    (∑ i : S, w i.val • v i.val) = ∑ i ∈ S, w i • v i := by
  rw [← Finset.sum_attach (s := S),show S.attach = Finset.univ from by ext; simp]

theorem scaled_simplexFace_region {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (S : Finset (Option (Fin d))) (hn : S.Nonempty) (x : Fin d → ℝ) :
    x ∈ (n:ℝ) • simplexFace (scaledSimplexBasis hm.ne') S ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, some i ∉ S → x i = 0) ∧
      ∑ i, x i ≤ (n:ℝ)*m ∧ (none ∉ S → ∑ i, x i = (n:ℝ)*m) := by
  classical
  let v : S → Fin d → ℝ := fun i => scaledSimplexVertex m i.val
  have hf : simplexFace (scaledSimplexBasis hm.ne') S = convexHull ℝ (range v) := by
    unfold simplexFace
    congr 1
    ext y
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩,
      by rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩⟩
  rw [hf]
  by_cases hz : n = 0
  · subst n
    let : Nonempty S := hn.to_subtype
    rw [Nat.cast_zero,zero_smul_set ((range_nonempty v).mono (subset_convexHull ℝ _))]
    simp only [zero_mul]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,_,hs,_⟩
      funext i
      have H := Finset.single_le_sum (f := x) (fun j _ => h j) (Finset.mem_univ i)
      exact (H.trans hs).antisymm (h i)
  · have hnm : 0 < (n:ℝ)*m := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) hm
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hz
    -- Extend the weights by zero outside the selected vertices.
    have weights (y : Fin d → ℝ) :
        y ∈ convexHull ℝ (range v) ↔
          ∃ w : Option (Fin d) → ℝ, (∀ i, 0 ≤ w i) ∧
            (∀ i, i ∉ S → w i = 0) ∧
            ∑ i, w i = 1 ∧ (∀ i : Fin d, y i = w (some i)*m) := by
      rw [convexHull_fintype_weights v]
      constructor
      · rintro ⟨a,ha,ha1,hay⟩
        let w (i : Option (Fin d)) := if hi : i ∈ S then a ⟨i,hi⟩ else 0
        have hx (i : S) : w i.val = a i := by simp [w,i.property]
        have h₀ (i : Option (Fin d)) (hi : i ∉ S) : w i = 0 := by simp [w,hi]
        have hsum : ∑ i, w i = ∑ i ∈ S, w i := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => h₀ i hi)
        refine ⟨w,fun i => by by_cases hi : i ∈ S <;> simp [w,hi,ha],h₀,?_,?_⟩
        · rw [hsum,← Finset.sum_attach]
          change (∑ i : S, w i.val) = 1
          simp_rw [hx]
          exact ha1
        · intro i
          rw [← hay]
          have H := sum_subtype_linear S w (scaledSimplexVertex m)
          simp_rw [hx] at H
          rw [show (∑ j : S, a j • v j) = ∑ j ∈ S, w j • scaledSimplexVertex m j from H,
            scaledSimplexVertex_sum_apply]
          by_cases hi : some i ∈ S
          · rw [ite_eq_left hi]
          · rw [ite_eq_right hi,h₀ _ hi,zero_mul]
      · rintro ⟨w,hw,h₀,hs,hy⟩
        refine ⟨fun i => w i.val,fun i => hw i.val,?_,?_⟩
        · rw [← hs]
          have H : ∑ i ∈ S, w i = ∑ i, w i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => h₀ i hi)
          rw [← H,← Finset.sum_attach (s := S),show S.attach = Finset.univ from by ext; simp]
        · rw [show (∑ i : S, w i.val • v i) = ∑ i ∈ S, w i • scaledSimplexVertex m i from
              sum_subtype_linear S w (scaledSimplexVertex m)]
          ext i
          rw [scaledSimplexVertex_sum_apply,hy]
          by_cases hi : some i ∈ S
          · rw [ite_eq_left hi]
          · rw [ite_eq_right hi,h₀ _ hi,zero_mul]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨w,hw,h₀,hs,hwy⟩ := (weights y).mp hy
      have hx (i : Fin d) : x i = (n:ℝ)*m*w (some i) := by
        rw [← he]
        change (n:ℝ)*y i = _
        rw [hwy]
        ring
      have hsum : ∑ i, x i = (n:ℝ)*m*(1-w none) := by
        simp_rw [hx]
        rw [← Finset.mul_sum]
        rw [Fintype.sum_option] at hs
        congr 1
        linarith
      refine ⟨fun i => hx i ▸ mul_nonneg hnm.le (hw _),
        fun i hi => by rw [hx,h₀ _ hi,mul_zero],?_,?_⟩
      · rw [hsum]
        exact mul_le_of_le_one_right hnm.le (by linarith [hw none])
      · intro h
        rw [hsum,h₀ _ h,sub_zero,mul_one]
    · rintro ⟨hx,h₀,hs,hnone⟩
      let w : Option (Fin d) → ℝ := fun i =>
        i.elim (((n:ℝ)*m - ∑ j,x j)/((n:ℝ)*m)) (fun j => x j/((n:ℝ)*m))
      let y : Fin d → ℝ := fun i => x i/(n:ℝ)
      refine ⟨y,(weights y).mpr ⟨w,?_,?_,?_,?_⟩,?_⟩
      · intro i
        cases i with
        | none => exact div_nonneg (sub_nonneg.mpr hs) hnm.le
        | some i => exact div_nonneg (hx i) hnm.le
      · intro i hi
        cases i with
        | none => simp [w,hnone hi]
        | some i => simp [w,h₀ i hi]
      · rw [Fintype.sum_option]
        simp only [w,Option.elim_none,Option.elim_some,← Finset.sum_div,← add_div]
        have H : (n:ℝ)*m - (∑ j,x j) + (∑ j,x j) = (n:ℝ)*m := by ring
        rw [H,div_self hnm.ne']
      · intro i
        dsimp [y,w]
        field_simp
      · ext i
        change (n:ℝ)*(x i/(n:ℝ)) = x i
        field_simp

#print axioms scaled_simplexFace_region
end KiwiLean.Wave1_1
