import KiwiLean.R411.KernelSignals

/-! # Local sign structure from a uniform bound on level crossings

If both sides of a level occurred arbitrarily close on the right, one
could choose arbitrarily many alternating samples. Moving the level by
a sufficiently small amount makes every sampled inequality strict.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

variable {f : ℝ → ℝ} {a s l x L b : ℝ} {m : ℕ}

private theorem crossings (hs : |s| = 1) (hx : x < L)
    (hp : ∀ y, x < y → ∃ t ∈ Ioo x y, 0 < s*f t)
    (hn : ∀ y, x < y → ∃ t ∈ Ioo x y, s*f t ≤ 0) (m : ℕ) :
    ∃ (y : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i < m, y i ∈ Ioo x L) ∧
      (∀ i, i+1 < m → y i < y (i+1)) ∧ ∀ ε ∈ Ioo 0 δ,
        ∀ i < m, 0 < (-((-1:ℝ)^m)*s)*(-1)^i*(f (y i)-s*ε) := by
  induction m with
  | zero => exact ⟨fun _ => 0,1,by norm_num,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨y,δ,hδ,hy,ho,hv⟩ := ih
    let u := if m = 0 then L else y 0
    have hu : x < u := by
      unfold u
      split
      · exact hx
      · exact (hy 0 (by omega)).1
    have hu' : u ≤ L := by
      unfold u
      split
      · exact le_rfl
      · exact (hy 0 (by omega)).2.le
    have ht : ∃ t ∈ Ioo x u, ∃ d ∈ Ioc 0 δ,
        ∀ ε ∈ Ioo 0 d, 0 < (-1:ℝ)^m * (s*f t - ε) := by
      rcases neg_one_pow_eq_or ℝ m with h|h
      · obtain ⟨t,ht,ht'⟩ := hp u hu
        refine ⟨t,ht,min δ (s*f t),⟨lt_min hδ ht',min_le_left _ _⟩,?_⟩
        intro ε hε
        rw [h,one_mul]
        exact sub_pos.mpr (lt_min_iff.mp hε.2).2
      · obtain ⟨t,ht,ht'⟩ := hn u hu
        refine ⟨t,ht,δ,⟨hδ,le_rfl⟩,?_⟩
        intro ε hε
        rw [h,neg_one_mul]
        linarith [hε.1]
    obtain ⟨t,ht,d,hd,ht'⟩ := ht
    let z (i : ℕ) : ℝ := Nat.casesOn i t y
    refine ⟨z,d,hd.1,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨ht.1,ht.2.trans_le hu'⟩
      | succ i => exact hy i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [u,z,show m ≠ 0 by omega] using ht.2
      | succ i => exact ho i (by omega)
    · intro ε hε i hi
      cases i with
      | zero =>
        change 0 < -((-1:ℝ)^(m+1))*s*(-1)^0*(f t-s*ε)
        rw [pow_succ,pow_zero,mul_one]
        have he : s*s = 1 := by rw [←sq,←sq_abs,hs,one_pow]
        convert ht' ε hε using 1
        linear_combination -((-1:ℝ)^m)*ε*he
      | succ i =>
        change 0 < -((-1:ℝ)^(m+1))*s*(-1)^(i+1)*(f (y i)-s*ε)
        rw [pow_succ,pow_succ]
        linarith only [hv ε ⟨hε.1,hε.2.trans_le hd.2⟩ i (by omega)]

theorem Limited.side (h : Limited f L) (hx : x < L) (hs : |s| = 1) :
    (∃ y > x, ∀ t ∈ Ioo x y, 0 < s*f t) ∨ (∃ y > x, ∀ t ∈ Ioo x y, s*f t ≤ 0) := by
  obtain ⟨M,hM⟩ := h
  by_contra! h
  obtain ⟨y,δ,hδ,hy,ho,hv⟩ := crossings hs hx h.2 h.1 (M+1)
  have he := hM (s*(δ/2)) (-((-1:ℝ)^(M+1))*s) (by simp [abs_mul,hs]) (M+1)
    ⟨y,fun i hi => (hy i hi).2,ho,hv _ ⟨by linarith,by linarith⟩⟩
  omega

theorem Limited.trichotomy (h : Limited f L) (hx : x < L) :
    (∃ y > x, ∀ t ∈ Ioo x y, 0 < f t) ∨ (∃ y > x, ∀ t ∈ Ioo x y, f t < 0) ∨
    (∃ y > x, ∀ t ∈ Ioo x y, f t = 0) := by
  rcases h.side hx (show |(1:ℝ)| = 1 by norm_num) with h₁|⟨y,hy,h₁⟩
  · exact Or.inl (by simpa using h₁)
  rcases h.side hx (show |(-1:ℝ)| = 1 by norm_num) with h₂|⟨z,hz,h₂⟩
  · exact Or.inr (Or.inl (by simpa using h₂))
  refine Or.inr (Or.inr ⟨min y z,lt_min hy hz,?_⟩)
  intro t ht
  have ha := h₁ t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩
  have hb := h₂ t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩
  linarith

#print axioms Limited.trichotomy
end KiwiLean.R411.Collar
