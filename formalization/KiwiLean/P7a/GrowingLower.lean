import KiwiLean.P7a.Budget

/-! A finite lower bound for growing deficits (§4). -/

namespace KiwiLean.P7a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {f b t : ℝ}

namespace Core

/-- Some exceptional vertex covers each crossing edge. -/
lemma covers (h : Core G A B S f) (hc : Covered G)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : G.Adj x y) :
    ∃ v ∈ S, G.Adj v x ∧ G.Adj v y := by
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.one_le_cast.mp (hc x y hxy))
  obtain ⟨hxv, hyv⟩ := mem_inter.mp hv
  have ha := (G.mem_neighborFinset x v).mp hxv
  have hb := (G.mem_neighborFinset y v).mp hyv
  refine ⟨v, ?_, ha.symm, hb.symm⟩
  have hm : v ∈ A ∪ B ∪ S := by rw [h.all]; exact mem_univ v
  rcases mem_union.mp hm with hab | hs
  · rcases mem_union.mp hab with hA | hB
    · exact (h.indA x hx v hA ha).elim
    · exact (h.indB y hy v hB hb).elim
  · exact hs

private def useful (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) (u : ℝ) :=
  S.filter fun v ↦ degOn G v A ≤ u ∧ degOn G v B ≤ u

private def inc (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
private lemma inc_nonneg (x y : V) : 0 ≤ inc G x y := by
  unfold inc
  split <;> norm_num

/-- A crossing edge can be charged either to a large missing degree at one
endpoint or to a rectangle whose two original sides have size at most b+t. -/
private lemma charge (h : Core G A B S f) (hc : Covered G) (hB : BookBound G b)
    (ht : 0 < t) (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
    inc G x y ≤ (B.card - degOn G x B) * t⁻¹ + (A.card - degOn G y A) * t⁻¹ +
      ∑ v ∈ useful G A B S (b+t), inc G v x * inc G v y := by
  have h₁ := mul_nonneg (sub_nonneg.mpr (degOn_le_card G x B)) (inv_nonneg.mpr ht.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr (degOn_le_card G y A)) (inv_nonneg.mpr ht.le)
  have h₃ : ∀ v ∈ useful G A B S (b+t), 0 ≤ inc G v x * inc G v y :=
    fun v _ ↦ mul_nonneg (inc_nonneg v x) (inc_nonneg v y)
  have h₄ := sum_nonneg h₃
  by_cases hxy : G.Adj x y
  · rw [show inc G x y = 1 by simp [inc, hxy]]
    obtain ⟨v, hv, hvx, hvy⟩ := h.covers hc hx hy hxy
    by_cases hA : degOn G v A ≤ b+t
    · by_cases hB' : degOn G v B ≤ b+t
      · have hv' : v ∈ useful G A B S (b+t) := mem_filter.mpr ⟨hv, hA, hB'⟩
        have h₅ := single_le_sum h₃ hv'
        rw [show inc G v x = 1 by simp [inc, hvx], show inc G v y = 1 by simp [inc, hvy]] at h₅
        linarith only [h₁, h₂, h₅]
      · have h₅ : t ≤ B.card - degOn G x B := by
          linarith only [hB', degOn_add_le G v x B, hB v x hvx]
        have h₆ := mul_le_mul_of_nonneg_right h₅ (inv_nonneg.mpr ht.le)
        rw [mul_inv_cancel₀ ht.ne'] at h₆
        linarith only [h₂, h₄, h₆]
    · have h₅ : t ≤ A.card - degOn G y A := by
        linarith only [hA, degOn_add_le G v y A, hB v y hvy]
      have h₆ := mul_le_mul_of_nonneg_right h₅ (inv_nonneg.mpr ht.le)
      rw [mul_inv_cancel₀ ht.ne'] at h₆
      linarith only [h₁, h₄, h₆]
  · rw [show inc G x y = 0 by simp [inc, hxy]]
    exact add_nonneg (add_nonneg h₁ h₂) h₄

private lemma area (R : Finset V) :
    (∑ x ∈ A, ∑ y ∈ B, ∑ v ∈ R, inc G v x * inc G v y) =
      ∑ v ∈ R, degOn G v A * degOn G v B := by
  simp_rw [degOn_eq_sum, sum_mul_sum]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  rfl

private lemma sum_charge (h : Core G A B S f) (hc : Covered G) (hB : BookBound G b)
    (ht : 0 < t) :
    (∑ x ∈ A, degOn G x B) ≤ size V / t * misses G A B +
      (useful G A B S (b+t)).card * (b+t)^2 := by
  have hsum := sum_le_sum (s := A) fun x hx ↦
    sum_le_sum (s := B) fun y hy ↦ h.charge hc hB ht x hx y hy
  have he (x : V) : (∑ y ∈ B, inc G x y) = degOn G x B := (degOn_eq_sum G x B).symm
  simp only [he, sum_add_distrib, sum_const, nsmul_eq_mul, area, ← sum_mul, ← mul_sum] at hsum
  have har : (∑ v ∈ useful G A B S (b+t), degOn G v A * degOn G v B) ≤
      (useful G A B S (b+t)).card * (b+t)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv ↦ ?_
    obtain ⟨ha,hb⟩ := (mem_filter.mp hv).2
    rw [sq]
    exact mul_le_mul ha hb (degOn_nonneg G v B) ((degOn_nonneg G v A).trans ha)
  have hs : (B.card : ℝ) + A.card ≤ size V := by
    linarith only [h.total, Nat.cast_nonneg (α := ℝ) S.card]
  have hmiss := mul_le_mul_of_nonneg_right hs
    (mul_nonneg (misses_nonneg G A B) (inv_nonneg.mpr ht.le))
  rw [← misses, ← misses, misses_comm G B A] at hsum
  rw [div_eq_mul_inv]
  linarith only [hmiss, hsum, har]

/-- Finite form of the growing-deficit lower bound. The witness counts
exceptional vertices with both rectangle sides at most b+t. The first
inequality bounds their number, the second the total area they must cover. -/
theorem growing_bound (h : Core G A B S f) {b t : ℝ} (hc : Covered G)
    (hB : BookBound G b) (hm : size V ^ 2 / 4 - f * size V ≤ edges G) (ht : 0 < t) :
    ∃ r : ℝ, 0 ≤ r ∧
      r * (size V / 2 - 2 * (b+t) - 100 * f) ≤ f * size V + (100*f)^2/4 ∧
      size V ^ 2 / 4 - (100*f) * size V / 2 -
        (f * size V + (100*f)^2/4) * (1 + size V / t) ≤ r * (b+t)^2 := by
  let R := useful G A B S (b+t)
  refine ⟨R.card, Nat.cast_nonneg _, ?_⟩
  have hn : 0 ≤ size V := by unfold size; positivity
  have hS : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hs := (sq_le_sq₀ hS (hS.trans h.small)).mpr h.small
  have hsum : 0 ≤ ∑ v ∈ S, (size V / 2 - deg G v) := sum_nonneg h.cost_nonneg
  have hbudget : misses G A B + (∑ v ∈ S, (size V / 2 - deg G v)) ≤
      f * size V + (100*f)^2/4 := by
    linarith only [h.budget hm, hs, sq_nonneg (((A.card : ℝ) - B.card) / 2)]
  constructor
  · calc
      _ = ∑ _v ∈ R, (size V / 2 - 2 * (b+t) - 100 * f) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R, (size V / 2 - deg G v) := by
        refine sum_le_sum fun v hv ↦ ?_
        obtain ⟨ha,hb⟩ := (mem_filter.mp hv).2
        linarith only [h.degree v, ha, hb, h.small]
      _ ≤ ∑ v ∈ S, (size V / 2 - deg G v) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ ↦ h.cost_nonneg v hv
      _ ≤ _ := by linarith only [hbudget, misses_nonneg G A B]
  · have hmiss : misses G A B ≤ f * size V + (100*f)^2/4 := by
      linarith only [hbudget, hsum]
    have hmiss' := mul_le_mul_of_nonneg_left hmiss (div_nonneg hn ht.le)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
    have hc' : (∑ x ∈ A, degOn G x B) ≤ size V / t * misses G A B +
        R.card * (b+t)^2 := h.sum_charge hc hB ht
    linarith only [hc', hmiss', h.edges_le, hm, hsum,
      mul_le_mul_of_nonneg_right h.small hn, sq_nonneg (100*f)]

end Core
end
end KiwiLean.P7a
