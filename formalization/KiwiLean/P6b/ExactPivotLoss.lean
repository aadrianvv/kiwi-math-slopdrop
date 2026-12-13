import KiwiLean.P6b.ExactPivotScore

/-! A linear number of missing cross edges in independent classes
lowers the effective collision cap by a fixed multiple of 1/n. The
reciprocal tangent converts that difference to a strict constant loss. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Reciprocal Finset Filter
open scoped Topology Classical
noncomputable section

def offset (t : ℕ) (ε : ℝ) (n : ℕ) := pivot t + (1-pivot t-2*ε)/(n:ℝ)

variable {H : ℝ → ℝ} {t : ℕ} {ε : ℝ}

theorem offset_tendsto (t : ℕ) (ε : ℝ) :
    Tendsto (offset t ε) atTop (𝓝 (pivot t)) := by
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := (hn.const_div_atTop (1-pivot t-2*ε)).const_add (pivot t)
  rw [add_zero] at hh
  exact hh

theorem offset_ratio (h : Scalar.Profile H) (ht : 1 ≤ t) (ε : ℝ) :
    Tendsto (fun n : ℕ ↦ modelB t H n (offset t ε n) / leading t n) atTop
      (𝓝 (Real.exp (-(((t:ℝ)+1)*ε)))) := by
  have hδ : Tendsto (fun n : ℕ ↦ (n:ℝ)*(offset t ε n - pivot t)) atTop
      (𝓝 (1-pivot t-2*ε)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [offset,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hl := moving_taylor (m := fun n : ℕ ↦ (n:ℝ)) (x := fun _ ↦ pivot t)
    (y := offset t ε) (tangent_strict h ht) tendsto_const_nhds (offset_tendsto t ε) hδ
  have he := (hl.neg.sub_const ((t:ℝ)/2)).rexp
  have heq : -((1-pivot t-2*ε)*(-((t:ℝ)+1)/2)) - (t:ℝ)/2 = -(((t:ℝ)+1)*ε) := by
    linarith only [mul_pivot t]
  rw [heq] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (modelB_div_leading h t hn (offset t ε n)).symm

theorem offset_entropy {V I : Type} [Fintype V] [Nonempty V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Scalar.Profile H) (c : V → I)
    (hi : ∀ x y, G.Adj x y → c x ≠ c y)
    (hcap : density G ≤ cap (pivot t) (Fintype.card V))
    (hD : ε*Fintype.card V ≤ (missingCount G c:ℝ))
    (hq : offset t ε (Fintype.card V) ≤ 1) :
    0 ≤ colorEntropyGap c H (offset t ε (Fintype.card V)) := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < ∑ i, partMass c i ^ 2 := by
    obtain ⟨i,hi'⟩ : ∃ i, 0 < partMass c i := by
      by_contra! hh
      have he := sum_nonpos (s := univ) (f := partMass c) (fun j _ ↦ hh j)
      rw [partMass_sum] at he
      exact zero_lt_one.not_ge he
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,mem_univ _,pow_pos hi' 2⟩
  have hc : (∑ i, partMass c i ^ 2) ≤ offset t ε (Fintype.card V) := by
    have hh := defect_density G c
    rw [(internal_zero G c).mpr hi,Nat.cast_zero,mul_zero,add_zero] at hh
    have he : n^2 * offset t ε (Fintype.card V) =
        n^2 * cap (pivot t) (Fintype.card V) - 2*ε*n := by
      change n^2*(pivot t+(1-pivot t-2*ε)/n) = n^2*(pivot t+(1-pivot t)/n) - 2*ε*n
      field_simp
      ring
    have hu := mul_le_mul_of_nonneg_left hcap (sq_nonneg n)
    have hd : n^2 * density G =
        (∑ i, ((colorPart c i).card:ℝ)^2) + 2*missingCount G c := hh
    have he' : ε*n ≤ (missingCount G c:ℝ) := hD
    simp only [partMass,div_pow,← sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    change (∑ i, ((colorPart c i).card:ℝ)^2) ≤ offset t ε (Fintype.card V)*n^2
    linarith only [he',hd,hu,he]
  have hE := h.entropy (partMass c) (partMass_nonneg c) (partMass_sum c)
  have hh := h.anti ⟨hpos,hc.trans hq⟩ ⟨hpos.trans_le hc,hq⟩ hc
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hE,hh])

#print axioms offset_ratio
#print axioms offset_entropy
end
end KiwiLean.P6b.Exact
