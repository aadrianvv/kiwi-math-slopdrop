import KiwiLean.R411.WeakVariation

/-! # Chebyshev spacing of alternating contacts

A contact too close to the left endpoint gives n+2 weakly alternating
values after a strict contraction of the independent variable.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma)
open Alternation (node node_mem node_step node_value)

variable {F G : ℝ → ℝ} {Y : ℕ → ℝ} {n i j m : ℕ} {σ L l γ : ℝ}

theorem grid_node (n i : ℕ) : grid ((i:ℝ)/n) = 1+node n i := by
  unfold grid node Alternation.angle
  rw [←mul_div_assoc,mul_comm Real.pi,sub_eq_add_neg]

private theorem at_contact (hi : F γ = (-1:ℝ)^i) (hx : γ ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    0 ≤ -((-1:ℝ)^n)*(-1)^i*diff n F γ := by
  have hh : |(T ℝ n).eval γ| ≤ 1 := by
    conv => lhs; rw [←Real.cos_arccos hx.1 hx.2,T_real_cos]
    exact Real.abs_cos_le_one _
  let a := (-1:ℝ)^n * (-1:ℝ)^i
  have ha : |a| = 1 := by simp [a,abs_mul]
  have hu : a*(T ℝ n).eval γ ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul,ha,one_mul]
  rw [neg_mul,diff,Pi.sub_apply,hi]
  change 0 ≤ -a*((T ℝ n).eval γ-a)
  have he : a*a = 1 := by rw [←sq,←sq_abs,ha,one_pow]
  linarith only [hu,he]

private theorem at_node (hn : 0 < n) (hf : JetClass n σ (-1) 1 F) (i : ℕ) :
    0 ≤ -((-1:ℝ)^n)*(-1)^(i+1)*diff n F (node n i) := by
  let a := (-1:ℝ)^n * (-1:ℝ)^i
  let c := (-1:ℝ)^n * F (node n i)
  have ha : |a| = 1 := by simp [a,abs_mul]
  have hu : a*c ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,ha,one_mul,show c = (-1:ℝ)^n*F (node n i) from rfl,abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul]
    exact hf.2.1 _ (node_mem _ _)
  rw [diff,Pi.sub_apply,node_value hn,pow_succ,show -((-1:ℝ)^n)*((-1)^i * -1) = a by
    unfold a; ring]
  change 0 ≤ a*(a-c)
  have he : a*a = 1 := by rw [←sq,←sq_abs,ha,one_pow]
  linarith only [hu,he]

private theorem joined (hn : 0 < n) (hf : JetClass n σ (-1) 1 F) (_hj : j < n)
    (hy : ∀ i ≤ j, Y i ∈ Icc (-1:ℝ) 1) (ho : ∀ i < j, Y i < Y (i+1))
    (hval : ∀ i ≤ j, F (Y i) = (-1:ℝ)^i) (hu : Y j < node n j) :
    Weak (diff n F) (n+2) := by
  let v (i : ℕ) := if i ≤ j then Y i else node n (i-1)
  refine ⟨-((-1:ℝ)^n),v,by simp,?_,?_,?_⟩
  · intro i _
    unfold v
    split
    · exact hy i ‹_›
    · exact node_mem _ _
  · intro i hi
    rcases lt_trichotomy i j with h|h|h
    · simp only [v,ite_eq_left h.le,ite_eq_left (show i+1 ≤ j from h)]
      exact ho i h
    · subst i; simpa [v]
    · simp only [v,ite_eq_right h.not_ge,ite_eq_right (by omega : ¬ i+1 ≤ j)]
      rw [show i+1-1 = i-1+1 by omega]
      exact node_step (by omega)
  · intro i _
    unfold v
    split
    · exact at_contact (hval i ‹_›) (hy i ‹_›) n
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using at_node hn hf (i-1)

theorem contact_spacing (hL : 2 ≤ L) (hf : IntervalAdmissible n 0 L F)
    (_hl : l ≤ L) (hm : ∀ i < n+m, Y i ∈ Icc 0 l)
    (ho : ∀ i < n+m, ∀ j < n+m, i < j → Y i < Y j)
    (hc : ∀ i < n+m, F (Y i) = (-1:ℝ)^i) (hj : j < n) :
    grid ((j:ℝ)/n) ≤ Y j := by
  have hn : 0 < n := by omega
  by_contra! h
  have h₀ := (hm j (by omega)).1
  have hp := h₀.trans_lt h
  obtain ⟨γ,hγ,hγ'⟩ := exists_between ((div_lt_one hp).mpr h)
  have hg := (div_nonneg h₀ hp.le).trans_lt hγ
  have hmap (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : γ+γ*x ∈ Icc 0 L :=
    ⟨by nlinarith [hx.1],by nlinarith [hx.2]⟩
  have hu := JetClass.transform (τ := sigma n) hf hn hmap
  have hs : |γ|^n*sigma n < sigma n := by
    rw [abs_of_pos hg]
    exact mul_lt_of_lt_one_left (by unfold sigma; positivity) (pow_lt_one₀ hg.le hγ' hn.ne')
  let u := fun i => Y i/γ-1
  have ht : u j < node n j := by
    rw [div_lt_iff₀ hp,grid_node] at hγ
    unfold u
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hg]
    linarith
  apply no_weak hn hu hs
  apply joined hn hu hj (Y := u) _ _ _ ht
  · intro i hi
    have hh : Y i ≤ Y j := by
      rcases hi.eq_or_lt with h|h
      · rw [h]
      exact (ho i (by omega) j (by omega) h).le
    exact ⟨by unfold u; linarith [div_nonneg (hm i (by omega)).1 hg.le],
      (sub_le_sub (div_le_div_of_nonneg_right hh hg.le) (le_refl 1)).trans
        (ht.le.trans (node_mem n j).2)⟩
  · intro i hi
    exact sub_lt_sub_right (div_lt_div_of_pos_right
      (ho i (by omega) (i+1) (by omega) (by omega)) hg) 1
  · intro i hi
    rw [rescale,show γ+γ*u i = Y i by unfold u; field_simp; ring]
    exact hc i (by omega)

#print axioms contact_spacing
end KiwiLean.R411.Collar
