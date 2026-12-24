import KiwiLean.P7a.Budget

/-! Retaining rectangles with bounded side lengths and charging their degrees
to the edge deficit. -/

namespace KiwiLean.P7a
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y S R : Finset V} {c b ε D : ℝ}

/-- The retained rectangles have controlled sides, and each discarded rectangle
has at least one side of size at most `D`. -/
structure Retained (G : SimpleGraph V) [DecidableRel G.Adj] (X Y S R : Finset V)
    (b ε D : ℝ) : Prop where
  sub : R ⊆ S
  left : ∀ v ∈ R, degOn G v X ≤ b + ε * size V
  right : ∀ v ∈ R, degOn G v Y ≤ b + ε * size V
  «omit» : ∀ v ∈ S, v ∉ R → degOn G v X ≤ D ∨ degOn G v Y ≤ D

lemma Retained.swap (h : Retained G X Y S R b ε D) : Retained G Y X S R b ε D :=
  ⟨h.sub, h.right, h.left, fun v hv h' => (h.omit v hv h').symm⟩

private lemma opposite_bound {t u : ℝ} (book : BookBound G b)
    (hM : misses G X Y ≤ t * u) (v : V) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : t < degOn G v X) : degOn G v Y ≤ b + u := by
  by_contra! h
  have hy : u < degOn G v Y - b := by linarith only [h]
  have hlt := mul_lt_mul_of_nonneg_of_pos hx hy.le ht (hu.trans_lt hy)
  exact hlt.not_ge ((book_misses G book v X Y).trans hM)

/-- A side of linear size forces a constant additive bound on the other side. -/
lemma thin_side (book : BookBound G b) (hM : misses G X Y ≤ D * (ε * size V))
    (v : V) (hx : ε * size V < degOn G v X) (hD : 0 < D) :
    degOn G v Y ≤ b + D := by
  have hε := nonneg_of_mul_nonneg_right ((misses_nonneg G X Y).trans hM) hD
  rw [mul_comm D] at hM
  exact opposite_bound book hM v hε hD.le hx

/-- Keep exactly the rectangles whose sides both exceed the constant cutoff. -/
lemma retain (S : Finset V) (book : BookBound G b)
    (hM : misses G X Y ≤ D * (ε * size V)) (hD : 0 < D) :
    ∃ R, Retained G X Y S R b ε D := by
  have hε := nonneg_of_mul_nonneg_right ((misses_nonneg G X Y).trans hM) hD
  have hM' := (misses_comm G Y X).trans_le hM
  refine ⟨S.filter (fun v ↦ D < degOn G v X ∧ D < degOn G v Y), filter_subset _ _, ?_, ?_, ?_⟩
  · exact fun v hv ↦ opposite_bound book hM' v hD.le hε (mem_filter.mp hv).2.2
  · exact fun v hv ↦ opposite_bound book hM v hD.le hε (mem_filter.mp hv).2.1
  · intro v hv h
    by_contra! hlarge
    exact h (mem_filter.mpr ⟨hv, hlarge⟩)

/-- Each retained vertex has degree at most `2b + 2D + |S|`, giving the
refined edge budget in (6). -/
lemma Retained.cost (r : Retained G X Y S R b ε D) (H : Core G X Y S c)
    (book : BookBound G b) (hm : size V ^ 2 / 4 - c * size V ≤ edges G)
    (hM : misses G X Y ≤ D * (ε * size V)) (hD : 0 < D) (hb : 2 * (ε * size V) ≤ b) :
    misses G X Y + (((X.card : ℝ) - Y.card) / 2) ^ 2 +
      R.card * (size V / 2 - 2 * b - 2 * D - S.card) ≤ c * size V + (S.card : ℝ) ^ 2 / 4 := by
  refine le_trans (add_le_add le_rfl ?_) (H.budget hm)
  calc
    _ = ∑ _v ∈ R, (size V / 2 - 2 * b - 2 * D - S.card) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ R, (size V / 2 - deg G v) := by
      refine sum_le_sum fun v hv ↦ ?_
      rcases le_or_gt (degOn G v X) (ε * size V) with hx | hx
      · linarith only [H.degree v, r.right v hv, hx, hb, hD]
      rcases le_or_gt (degOn G v Y) (ε * size V) with hy | hy
      · linarith only [H.degree v, r.left v hv, hy, hb, hD]
      have hM' := (misses_comm G Y X).trans_le hM
      linarith only [H.degree v, thin_side book hM v hx hD, thin_side book hM' v hy hD]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg r.sub fun v hv _ ↦ H.cost_nonneg v hv

end KiwiLean.P7a
