import KiwiLean.R411.StationaryInterval

/-! # Alternation and the mean value theorem

Choose derivative samples between successive opposite signs. One value
may be zero when its two neighbors are nonzero.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set

variable {f : ℝ → ℝ} {m n k : ℕ} {u : ℕ → ℝ} {s : ℝ}

def Samples (f : ℝ → ℝ) (m : ℕ) :=
  ∃ (s : ℝ) (u : ℕ → ℝ), (∀ i < m, u i ∈ Icc (-1:ℝ) 1) ∧
    (∀ i, i+1 < m → u i < u (i+1)) ∧ ∀ i < m, 0 < s * (-1)^i * f (u i)

theorem signed_mvt (hd : Differentiable ℝ f) {a b : ℝ} (hab : a < b) (i : ℕ)
    (hs : 0 < s * (-1)^i * f a + s * (-1)^(i+1) * f b) :
    ∃ t ∈ Ioo a b, 0 < -s * (-1)^i * deriv f t := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab hd.continuous.continuousOn hd.differentiableOn
  refine ⟨t,ht,?_⟩
  rw [he,← mul_div_assoc]
  apply div_pos _ (sub_pos.mpr hab)
  rw [pow_succ] at hs
  convert hs using 1
  ring

theorem weak_step (hd : Differentiable ℝ f) (hm : ∀ i < m+1, u i ∈ Icc (-1:ℝ) 1)
    (ho : ∀ i < m, u i < u (i+1))
    (hs : ∀ i < m, 0 < s * (-1)^i * f (u i) + s * (-1)^(i+1) * f (u (i+1))) :
    Samples (deriv f) m := by
  have he (i : ℕ) : ∃ t, i < m →
      t ∈ Ioo (u i) (u (i+1)) ∧ 0 < -s * (-1)^i * deriv f t := by
    by_cases h : i < m
    · obtain ⟨t,ht,ht'⟩ := signed_mvt hd (ho i h) i (hs i h)
      exact ⟨t,fun _ => ⟨ht,ht'⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using he
  refine ⟨-s,t,?_,?_,fun i hi => (ht i hi).2⟩
  · intro i hi
    exact ⟨(hm i (by omega)).1.trans (ht i hi).1.1.le,
      (ht i hi).1.2.le.trans (hm (i+1) (by omega)).2⟩
  · intro i hi
    exact (ht i (by omega)).1.2.trans (ht (i+1) hi).1.1

theorem Samples.step (h : Samples f (m+1)) (hd : Differentiable ℝ f) :
    Samples (deriv f) m := by
  obtain ⟨s,u,hm,ho,hs⟩ := h
  exact weak_step (s := s) hd hm (fun i hi => ho i (by omega))
    (fun i hi => add_pos (hs i (by omega)) (hs (i+1) (by omega)))

theorem Samples.shorten (h : Samples f n) (hm : m ≤ n) : Samples f m := by
  obtain ⟨s,u,hx,ho,hs⟩ := h
  exact ⟨s,u,fun i hi => hx i (hi.trans_le hm),fun i hi => ho i (hi.trans_le hm),
    fun i hi => hs i (hi.trans_le hm)⟩

theorem Samples.iterate (h : Samples f (m+k)) (hd : ContDiff ℝ (n:ℕ) f) (hk : k ≤ n) :
    Samples (iteratedDeriv k f) m := by
  induction k generalizing m with
  | zero => simpa
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih (m := m+1) (by rwa [show m+1+k = m+(k+1) by omega]) (by omega)).step
      ((contDiff_nat_iff_iteratedDeriv.mp hd).2 _ (by omega))

theorem Samples.not_monotone (h : Samples f 3) (hf : MonotoneOn f (Icc (-1) 1)) : False := by
  obtain ⟨s,u,hx,ho,hs⟩ := h
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  norm_num at h0 h1 h2
  rcases le_total 0 s with hp|hp
  · linarith [mul_le_mul_of_nonneg_left (hf (hx 0 (by decide)) (hx 1 (by decide))
      (ho 0 (by decide)).le) hp]
  · linarith [mul_le_mul_of_nonpos_left (hf (hx 1 (by decide)) (hx 2 (by decide))
      (ho 1 (by decide)).le) hp]

theorem Samples.endpoint (h : Samples f m) (hd : Differentiable ℝ f) (hz : f 1 = 0) :
    Samples (deriv f) m := by
  obtain ⟨s,u,hx,ho,hs⟩ := h
  let v (i : ℕ) := if i < m then u i else 1
  apply weak_step (u := v) (s := s) hd
  · intro i _
    unfold v
    split
    · exact hx _ ‹_›
    · exact ⟨by norm_num,le_rfl⟩
  · intro i hi
    rw [show v i = u i from ite_eq_left hi]
    by_cases hj : i+1 < m
    · exact (ho i hj).trans_eq (ite_eq_left hj).symm
    rw [show v (i+1) = 1 from ite_eq_right hj]
    refine lt_of_le_of_ne (hx i hi).2 ?_
    intro he
    have hh := hs i hi
    simp [he,hz] at hh
  · intro i hi
    rw [show v i = u i from ite_eq_left hi]
    apply add_pos_of_pos_of_nonneg (hs i hi)
    by_cases hj : i+1 < m
    · rw [show v (i+1) = u (i+1) from ite_eq_left hj]
      exact (hs _ hj).le
    · simp [v,hj,hz]

#print axioms Samples.endpoint
#print axioms Samples.iterate
end KiwiLean.R411.Alternation
