import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

open Finset Polynomial InnerProductSpace
open scoped BigOperators

namespace KiwiLean.Wave4_5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

noncomputable def mixedTerm (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ)
    (x y : Fin d → E) (s : Finset (Fin d)) : ℝ :=
  ω (s.piecewise y x)

noncomputable def mixedPoly (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (x y : Fin d → E) : ℝ[X] :=
  ∑ s : Finset (Fin d), monomial s.card (mixedTerm ω x y s)

theorem mixed_scaled (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (x y : Fin d → E)
    (s : Finset (Fin d)) (t : ℝ) :
    ω (s.piecewise (t • y) x) = t^s.card * mixedTerm ω x y s := by
  have he : s.piecewise (t • y) x =
      s.piecewise (fun i => t • (s.piecewise y x i)) (s.piecewise y x) := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  rw [he]
  change ω.toMultilinearMap
      (s.piecewise (fun i => t • (s.piecewise y x i)) (s.piecewise y x)) = _
  rw [ω.toMultilinearMap.map_piecewise_smul]
  simp [mixedTerm]

theorem eval_mixedPoly (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (x y : Fin d → E) (t : ℝ) :
    (mixedPoly ω x y).eval t = ω (x + t • y) := by
  rw [add_comm]
  change _ = ω.toMultilinearMap (t • y + x)
  rw [ω.toMultilinearMap.map_add_univ]
  unfold mixedPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Polynomial.eval_monomial]
  change _ = ω (s.piecewise (t • y) x)
  rw [mixed_scaled]
  ring

theorem coeff_mixedPoly (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (x y : Fin d → E) (r : ℕ) :
    (mixedPoly ω x y).coeff r =
      ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard r, mixedTerm ω x y s := by
  unfold mixedPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powersetCard, eq_comm]

noncomputable def colorSet {κ : Type*} [DecidableEq κ] (a : κ) (l : Fin d → κ) : Finset κ :=
  insert a (Finset.univ.image l)

theorem mixed_vanishes_of_few_colors {κ : Type*} [DecidableEq κ]
    (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (x : Fin d → E) (v : κ → E) (a : κ) (l : Fin d → κ)
    (s : Finset (Fin d)) (h : (colorSet a l).card ≤ s.card) :
    mixedTerm ω x (fun i => v (l i) - v a) s = 0 := by
  classical
  by_cases h0 : ∃ i ∈ s, l i = a
  · obtain ⟨i,hi,he⟩ := h0
    apply ω.toMultilinearMap.map_coord_zero i
    simp [hi,he]
  by_cases hdup : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ l i = l j
  · obtain ⟨i,hi,j,hj,hij,he⟩ := hdup
    exact ω.map_eq_zero_of_eq _ (by simp [hi,hj,he]) hij
  have hinj : Set.InjOn l ↑s := by
    intro i hi j hj he
    by_contra hn
    exact hdup ⟨i,hi,j,hj,hn,he⟩
  have hnot : a ∉ s.image l := by
    intro ha
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
    exact h0 ⟨i,hi,he⟩
  have hsmall : insert a (s.image l) ⊆ colorSet a l := by
    apply Finset.insert_subset_insert
    exact Finset.image_subset_image (Finset.subset_univ _)
  have hc := Finset.card_le_card hsmall
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at hc
  omega

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

/-- Hadamard's sharp bound for the oriented Euclidean volume form. -/
theorem volumeForm_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = d)]
    (o : Orientation ℝ E (Fin d)) (x : Fin d → E) :
    |o.volumeForm x| ≤ ∏ i, ‖x i‖ := by
  have hd : Module.finrank ℝ E = Fintype.card (Fin d) := by simpa using (Fact.out : Module.finrank ℝ E = d)
  let b := gramSchmidtOrthonormalBasis hd x
  rw [o.volumeForm_robust' b, gramSchmidtOrthonormalBasis_det hd x, Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    calc
      _ ≤ ‖b i‖ * ‖x i‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [b.orthonormal.norm_eq_one i,one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

theorem mixed_term_abs (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ)
    (hω : ∀ z, |ω z| ≤ ∏ i, ‖z i‖)
    (x y : Fin d → E) (s : Finset (Fin d)) (δ D : ℝ)
    (_hδ : 0 ≤ δ) (_hD : 0 ≤ D)
    (hx : ∀ i, ‖x i‖ ≤ δ) (hy : ∀ i, ‖y i‖ ≤ D) :
    |mixedTerm ω x y s| ≤ D^s.card * δ^(d-s.card) := by
  classical
  calc
    _ ≤ ∏ i, ‖s.piecewise y x i‖ := hω _
    _ ≤ ∏ i : Fin d, if i ∈ s then D else δ := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact norm_nonneg _
      · intro i _
        by_cases hi : i ∈ s <;> simp [hi,hx,hy]
    _ = _ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ s)]
      have hs : (Finset.univ.filter fun i : Fin d => i ∈ s) = s := by simp
      have hc : (Finset.univ.filter fun i : Fin d => i ∉ s) = sᶜ := by
        ext i; simp
      rw [hs,hc]
      have h1 : (∏ i ∈ s, if i ∈ s then D else δ) = D^s.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl (fun i hi => by simp [hi])
      have h2 : (∏ i ∈ sᶜ, if i ∈ s then D else δ) = δ^(d-s.card) := by
        have hcard : (sᶜ).card = d - s.card := by rw [Finset.card_compl,Fintype.card_fin]
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
      rw [h1,h2]

theorem coeff_abs_bound (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ)
    (hω : ∀ z, |ω z| ≤ ∏ i, ‖z i‖) (x y : Fin d → E) (r : ℕ) (δ D : ℝ)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hx : ∀ i, ‖x i‖ ≤ δ) (hy : ∀ i, ‖y i‖ ≤ D) :
    |(mixedPoly ω x y).coeff r| ≤ (d.choose r : ℝ) * (D^r * δ^(d-r)) := by
  classical
  rw [coeff_mixedPoly]
  calc
    _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard r, |mixedTerm ω x y s| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin d)).powersetCard r, D^r * δ^(d-r) := by
      apply Finset.sum_le_sum
      intro s hs
      have H := mixed_term_abs ω hω x y s δ D hδ hD hx hy
      rwa [(Finset.mem_powersetCard.mp hs).2] at H
    _ = _ := by simp

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The exact weighted inequality from the signed-volume conservation identity. -/
theorem weighted_cell_bound {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (ω : E [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ∀ v, |ω v| ≤ ∏ i, ‖v i‖)
    (x : ι → Fin d → E) (labelVertex : κ → E) (baseLabel : ι → κ) (label : ι → Fin d → κ)
    (weight : ι → ℝ) (hw : ∀ c, |weight c| ≤ 1)
    (δ : ι → ℝ) (D V : ℝ) (hD : 0 < D) (hδ : ∀ c, 0 ≤ δ c)
    (hx : ∀ c i, ‖x c i‖ ≤ δ c)
    (hy : ∀ c i, ‖labelVertex (label c i) - labelVertex (baseLabel c)‖ ≤ D)
    (hvol : ∀ t : ℝ, 0 ≤ t → (∑ c, weight c * ω (x c + t •
      (fun i => labelVertex (label c i) - labelVertex (baseLabel c)))) = (1+t)^d * V)
    (r : ℕ) (hr : r ≤ d) :
    V / D^r ≤ ∑ c ∈ Finset.univ.filter (fun c => r < (colorSet (baseLabel c) (label c)).card),
      δ c ^ (d-r) := by
  classical
  let y (c : ι) (i : Fin d) := labelVertex (label c i) - labelVertex (baseLabel c)
  let p (c : ι) := C (weight c) * mixedPoly ω (x c) (y c)
  have he : (∑ c, p c) = (X+1)^d * C V := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Set.Infinite (Set.range (fun n : ℕ => (n : ℝ))) :=
      Set.infinite_range_of_injective (fun i j h => by exact_mod_cast h)
    apply hi.mono
    rintro t ⟨n,rfl⟩
    change (∑ c, p c).eval (n : ℝ) = ((X+1)^d * C V).eval (n : ℝ)
    rw [eval_finsetSum]
    simp_rw [p, eval_mul, eval_mixedPoly, eval_pow, eval_add, eval_X,eval_one,eval_C,add_comm (n : ℝ)]
    exact hvol n (by positivity)
  have HC := congrArg (fun q : ℝ[X] => q.coeff r) he
  rw [Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,Polynomial.coeff_X_add_one_pow] at HC
  let G := Finset.univ.filter (fun c => r < (colorSet (baseLabel c) (label c)).card)
  have HG : (∑ c, (p c).coeff r) = ∑ c ∈ G, (p c).coeff r := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : r < (colorSet (baseLabel c) (label c)).card
    · simp [h]
    · have hzero : (p c).coeff r = 0 := by
        change (C (weight c) * mixedPoly ω (x c) (y c)).coeff r = 0
        rw [Polynomial.coeff_C_mul]
        have H : (mixedPoly ω (x c) (y c)).coeff r = 0 := by
          rw [coeff_mixedPoly]
          apply Finset.sum_eq_zero
          intro s hs
          have hcard := (Finset.mem_powersetCard.mp hs).2
          exact mixed_vanishes_of_few_colors ω (x c) labelVertex (baseLabel c) (label c) s
            (by rw [hcard]; exact le_of_not_gt h)
        rw [H,mul_zero]
      simp [h,hzero]
  rw [HG] at HC
  have HB : (d.choose r : ℝ) * V ≤ (d.choose r : ℝ) * D^r * ∑ c ∈ G, δ c ^ (d-r) := by
    rw [← HC, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have H := coeff_abs_bound ω hω (x c) (y c) r (δ c) D (hδ c) hD.le (hx c) (hy c)
    change (C (weight c) * mixedPoly ω (x c) (y c)).coeff r ≤ _
    rw [Polynomial.coeff_C_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    have H' := mul_le_of_le_one_left (abs_nonneg ((mixedPoly ω (x c) (y c)).coeff r)) (hw c)
    exact H'.trans (by simpa only [mul_assoc] using H)
  have hchoose : (0 : ℝ) < d.choose r := by exact_mod_cast Nat.choose_pos hr
  apply (div_le_iff₀ (pow_pos hD r)).2
  rw [mul_comm _ (D^r)]
  apply (mul_le_mul_iff_right₀ hchoose).mp
  simpa only [mul_assoc] using HB

end KiwiLean.Wave4_5
