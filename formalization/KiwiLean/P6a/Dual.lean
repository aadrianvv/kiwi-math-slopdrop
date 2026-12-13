module

public import KiwiLean.P6a.GraphEntropyAverage
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
The tight clique law by dual optimization. Maximize the product of the
vertex marginals over probability laws on cliques. Moving the maximizing
law toward any individual clique gives the desired primal inequality.
-/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def laws (G : SimpleGraph V) :=
  {w : Finset V → ℝ | (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1} ∩ {w | ∀ S : Finset V, ¬ G.IsClique (S : Set V) → w S = 0}

private def marg (w : Finset V → ℝ) (i : V) :=
  ∑ S : Finset V, if i ∈ S then w S else 0

omit [DecidableEq V] in
private lemma compact_laws (G : SimpleGraph V) : IsCompact (laws G) := by
  have hc : IsCompact {w : Finset V → ℝ | (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1} := by
    refine (isCompact_Icc (a := (0 : Finset V → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · rw [Set.ofPred_and]
      refine IsClosed.inter isClosed_Ici (isClosed_eq ?_ continuous_const)
      exact continuous_finsetSum _ (fun S _ => continuous_apply S)
    · intro w hw
      exact ⟨hw.1, fun S => (single_le_sum (fun T _ => hw.1 T) (mem_univ S)).trans_eq hw.2⟩
  refine hc.inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun S => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply S) continuous_const

private lemma marg_nonneg {G : SimpleGraph V} {w : Finset V → ℝ} (hw : w ∈ laws G)
    (i : V) : 0 ≤ marg w i :=
  sum_nonneg fun S _ => ite_nonneg (hw.1.1 S) le_rfl

/-- Uniform weight on the set of all cliques gives each singleton positive mass. -/
private lemma positive_law (G : SimpleGraph V) :
    ∃ w ∈ laws G, ∀ i, 0 < marg w i := by
  classical
  let T := (univ : Finset (Finset V)).filter fun S : Finset V => G.IsClique (S : Set V)
  have he : ∅ ∈ T := by simp [T]
  have hc : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,he⟩)
  let w (S : Finset V) : ℝ := if S ∈ T then (T.card : ℝ)⁻¹ else 0
  have hw (S : Finset V) : 0 ≤ w S := ite_nonneg (by positivity) le_rfl
  have ht : ∑ S, w S = 1 := by
    unfold w
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hc.ne']
  refine ⟨w, ⟨⟨hw, ht⟩, ?_⟩, ?_⟩
  · intro S hs
    simp [w,T,hs]
  · intro i
    have hs : ({i} : Finset V) ∈ T := by simp [T]
    have hi : 0 < (if i ∈ ({i} : Finset V) then w {i} else 0) := by
      simp only [mem_singleton, ↓reduceIte, w, hs]
      positivity
    exact hi.trans_le (single_le_sum (f := fun S => if i ∈ S then w S else 0)
      (fun S _ => ite_nonneg (hw S) le_rfl) (mem_univ _))

private lemma max_law (G : SimpleGraph V) :
    ∃ w ∈ laws G, (∀ i, 0 < marg w i) ∧ IsMaxOn (fun u => ∏ i, marg u i) (laws G) w := by
  obtain ⟨u, hu, hp⟩ := positive_law G
  have hc : Continuous (fun w : Finset V → ℝ => ∏ i, marg w i) := by
    refine continuous_finsetProd _ (fun i _ => continuous_finsetSum _ ?_)
    intro S _
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte]
      exact continuous_apply _
    · simp only [h, ↓reduceIte]
      exact continuous_const
  obtain ⟨w, hw, hmax⟩ := (compact_laws G).exists_isMaxOn ⟨u,hu⟩ hc.continuousOn
  have hpos : 0 < ∏ i, marg w i := (prod_pos (fun i _ => hp i)).trans_le (hmax hu)
  exact ⟨w,hw,fun i => (marg_nonneg hw i).lt_of_ne
    (prod_ne_zero_iff.mp hpos.ne' i (mem_univ i)).symm,hmax⟩

/-- A one-sided maximum at zero bounds the derivative of a product of affine factors. -/
private lemma slope_sum (a : V → ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (∏ i, (1 + t * a i)) ≤ 1) :
    ∑ i, a i ≤ 0 := by
  have hd (i : V) : HasDerivAt (fun t => 1 + t * a i) (a i) (0 : ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (a i)).const_add 1
  have hprod : HasDerivAt (fun t => ∏ i, (1 + t * a i)) (∑ i, a i) (0 : ℝ) := by
    simpa using HasDerivAt.fun_finsetProd (u := univ) (f := fun i t => 1 + t * a i)
      (f' := a) (fun i _ => hd i)
  apply le_of_tendsto hprod.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  simp only [zero_add, zero_mul, add_zero, prod_const_one, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr (h t ht.1 ht.2))

private def mix (w : Finset V → ℝ) (S : Finset V) (t : ℝ) (T : Finset V) :=
  (1-t) * w T + if T = S then t else 0

private lemma mix_mem {G : SimpleGraph V} {w : Finset V → ℝ} (hw : w ∈ laws G)
    {S : Finset V} (hs : G.IsClique (S : Set V)) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    mix w S t ∈ laws G := by
  refine ⟨⟨fun T => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1.1 T))
    (ite_nonneg ht.le le_rfl), ?_⟩, ?_⟩
  · simp [mix,sum_add_distrib,← mul_sum,hw.1.2]
  · intro T hT
    have hne : T ≠ S := by rintro rfl; contradiction
    simp [mix, hne, hw.2 T hT]

private lemma mix_marg (w : Finset V → ℝ) (S : Finset V) (t : ℝ) (i : V) :
    marg (mix w S t) i = (1-t) * marg w i + if i ∈ S then t else 0 := by
  unfold marg mix
  simp_rw [← sum_filter]
  rw [sum_add_distrib, ← mul_sum]
  simp

/-- The derivative in the direction of S gives the clique constraint. -/
private lemma reciprocal_sum {G : SimpleGraph V} {w : Finset V → ℝ} (hw : w ∈ laws G)
    (hp : ∀ i, 0 < marg w i) (hmax : IsMaxOn (fun u => ∏ i, marg u i) (laws G) w)
    (S : Finset V) (hs : G.IsClique (S : Set V)) :
    ∑ i ∈ S, (marg w i)⁻¹ ≤ (Fintype.card V : ℝ) := by
  let a (i : V) := (if i ∈ S then (marg w i)⁻¹ else 0) - 1
  have he (t : ℝ) (i : V) : marg (mix w S t) i = marg w i * (1 + t * a i) := by
    rw [mix_marg]
    unfold a
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have := hp i
      field_simp
      ring
    simp only [hi, ↓reduceIte]
    ring
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : ∏ i, (1 + t * a i) ≤ 1 := by
    have hu : ∏ i, marg (mix w S t) i ≤ ∏ i, marg w i := hmax (mix_mem hw hs ht ht')
    simp_rw [he t, prod_mul_distrib] at hu
    apply le_of_mul_le_mul_left _ (prod_pos (s := univ) (fun i _ => hp i))
    rwa [mul_one]
  have hsum := slope_sum a h
  simp only [a, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  exact sub_nonpos.mp hsum

/-- Normalized reciprocal marginals of a maximizing law form a feasible
point, and every clique in the support must be tight since the average
clique weight is one. -/
private theorem exists_max_tightLaw [Nonempty V] (G : SimpleGraph V) :
    ∃ x w, TightLaw G x w ∧ IsMaxOn (fun u => ∏ i, marg u i) (laws G) w := by
  obtain ⟨w, hw, hp, hmax⟩ := max_law G
  let x (i : V) := (marg w i)⁻¹ / (Fintype.card V : ℝ)
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hx (i : V) : 0 < x i := div_pos (inv_pos.mpr (hp i)) hn
  have hm (i : V) : marg w i * x i = 1 / (Fintype.card V : ℝ) := by
    unfold x
    rw [← mul_div_assoc, mul_inv_cancel₀ (hp i).ne']
  have hf : Feasible G x := by
    intro S hs
    simp only [x, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_one hn]
    exact reciprocal_sum hw hp hmax S hs
  have hc (S : Finset V) (hs : 0 < w S) : G.IsClique (S : Set V) :=
    Classical.byContradiction fun h => hs.ne' (hw.2 S h)
  have havg : ∑ S, w S * ∑ i ∈ S, x i = 1 := by
    simpa [hn.ne'] using marginal_average (w := w) (x := x) hm (fun _ => 1)
  have hslack (S : Finset V) : 0 ≤ w S * (1 - ∑ i ∈ S, x i) := by
    rcases (hw.1.1 S).eq_or_lt with he | hs
    · simp [← he]
    exact mul_nonneg hs.le (sub_nonneg.mpr (hf S (hc S hs)))
  have hz : ∑ S, w S * (1 - ∑ i ∈ S, x i) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw.1.2, havg, sub_self]
  refine ⟨x, w, ⟨hx, hf, hw.1.1, hw.1.2, ?_, hm⟩, hmax⟩
  intro S hs
  have hzero := (sum_eq_zero_iff_of_nonneg (fun S _ => hslack S)).mp hz S (mem_univ S)
  exact ⟨hc S hs, (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hs.ne')).symm⟩

/-- Every nonempty finite graph admits a probability law on tight cliques. -/
theorem exists_tightLaw [Nonempty V] (G : SimpleGraph V) :
    ∃ x w, TightLaw G x w := by
  obtain ⟨x,w,h,_⟩ := exists_max_tightLaw G
  exact ⟨x,w,h⟩

/-- The primal logarithmic optimum and the dual product optimum.
The dual vector consists of the vertex marginals of the tight clique law. -/
theorem exists_optimal_dual [Nonempty V] (G : SimpleGraph V) :
    ∃ (x y : V → ℝ) (w : Finset V → ℝ), TightLaw G x w ∧
      (∀ i, y i = ∑ S : Finset V, if i ∈ S then w S else 0) ∧
      (∀ i, 0 < y i) ∧ (∀ i, y i * x i = 1 / (Fintype.card V : ℝ)) ∧
      (∀ z : V → ℝ, (∀ i, 0 < z i) → Feasible G z →
        ∑ i, Real.log (z i) ≤ ∑ i, Real.log (x i)) ∧
      ∀ u : Finset V → ℝ, (∀ S, 0 ≤ u S) → ∑ S, u S = 1 →
        (∀ S, 0 < u S → G.IsClique (S : Set V)) →
        (∏ i : V, ∑ S : Finset V, if i ∈ S then u S else 0) ≤ ∏ i, y i := by
  obtain ⟨x,w,h,hmax⟩ := exists_max_tightLaw G
  refine ⟨x, marg w, w, h, fun i => rfl, ?_, h.marginal,
    fun _ hz hf => h.optimal hz hf, ?_⟩
  · intro i
    apply pos_of_mul_pos_left _ (h.pos i).le
    change 0 < (∑ S : Finset V, if i ∈ S then w S else 0) * x i
    rw [h.marginal]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · intro u hu ht hs
    refine hmax (a := u) ⟨⟨hu,ht⟩,fun S hS => ?_⟩
    exact le_antisymm (le_of_not_gt fun hpos => hS (hs S hpos)) (hu S)

end
end KiwiLean.P6a
