module

public import KiwiLean.P6a.Entropy
public import KiwiLean.P6a.Layers
public import KiwiLean.P6a.Chains
public import KiwiLean.P6a.Rounding
public import Mathlib.Data.Nat.Choose.Cast

/-! Attaining the extremal rates with successive antichain layers
and disjoint chains. Both constructions use the same rounding estimate. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Topology

variable {h : ℝ → ℝ} {δ ε p : ℝ}

/-- Approach p from below to leave strict slack in the collision bound. -/
private lemma nearby_law (H : Scalar.Profile h) (hp : p ∈ Set.Ioc (0:ℝ) 1) (he : 0 < ε) :
    ∃ (d : ℕ) (z : Fin d → ℝ), (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
      (∑ i, z i ^ 2) < p ∧ -(∑ i, z i * Real.log (z i)) < h p + ε := by
  have hc : ContinuousWithinAt h (Set.Iio p) p :=
    (H.continuous p hp).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hp.1) fun _ hx => ⟨hx.1, hx.2.le.trans hp.2⟩)
  have he' := hc.tendsto.eventually_lt_const (lt_add_of_pos_right (h p) he)
  obtain ⟨x,hx,hx'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hp.1)).and he').exists
  obtain ⟨d,z,hz,hs,hq,hl⟩ := H.attained ⟨hx.1,hx.2.le.trans hp.2⟩
  exact ⟨d,z,hz,hs,hq.trans_lt hx.2,hl.trans_lt hx'⟩

private lemma factorial_prod_pos {d : ℕ} (m : Fin d → ℕ) :
    0 < ((∏ i, (m i).factorial : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (prod_pos fun i _ => Nat.factorial_pos (m i))

private lemma rate_bound {d n : ℕ} (m : Fin d → ℕ) {y : ℝ} (hn : 0 < (n : ℝ))
    (hl : (Real.log (n.factorial : ℝ) - ∑ i, Real.log ((m i).factorial : ℝ)) / n < y) :
    (n.factorial : ℝ) / ((∏ i, (m i).factorial : ℕ) : ℝ) ≤ Real.exp (n * y) := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have ht := factorial_prod_pos m
  rw [← Real.log_le_iff_le_exp (div_pos hf ht), Real.log_div hf.ne' ht.ne', Nat.cast_prod,
    Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Nat.factorial_pos (m i))).ne'), mul_comm]
  exact ((div_lt_iff₀ hn).mp hl).le

/-- The strict margins in the chosen law absorb the rounding errors in
both collision probability and normalized log multinomial coefficient. -/
private lemma rounded_law (H : Scalar.Profile h) (hp : p ∈ Set.Ioc (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (m : Fin d → ℕ), (∑ i, m i) = n ∧
      (∑ i, (m i : ℝ)^2) ≤ p * (n:ℝ)^2 ∧
      (n.factorial : ℝ) / ((∏ i, (m i).factorial : ℕ) : ℝ) ≤ Real.exp (n * (h p + ε)) := by
  obtain ⟨d,z,hz,hs,hq,hl⟩ := nearby_law H hp he
  have hd : 0 < d := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst d
    simp at hs
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨m,hm,hq',hl'⟩ := exists_rounding z hz hs
  filter_upwards [eventually_gt_atTop (0:ℕ), hq'.eventually_lt_const hq,
    hl'.eventually_lt_const hl] with n hn hq₀ hl₀
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact ⟨d,m n,hm n,((div_lt_iff₀ (pow_pos hn' 2)).mp hq₀).le,rate_bound (m n) hn' hl₀⟩

private lemma layer_comparisons {d n c : ℕ} (m : Fin d → ℕ) (hd : 0 < δ)
    (hc : 2*c + (∑ i, (m i)^2) = n^2)
    (hq : (∑ i, (m i : ℝ)^2) ≤ (1-δ)*(n:ℝ)^2) :
    δ * (n.choose 2 : ℝ) ≤ c := by
  have hc' : 2*(c : ℝ) + (∑ i, (m i : ℝ)^2) = (n:ℝ)^2 := by exact_mod_cast hc
  rw [Nat.cast_choose_two]
  linarith only [hc', hq, mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]

private lemma disjoint_comparisons {d n c : ℕ} (m : Fin d → ℕ) (hd : δ < 1)
    (hc : 2*c + n = ∑ i, (m i)^2)
    (hq : (∑ i, (m i : ℝ)^2) ≤ δ*(n:ℝ)^2) :
    (c : ℝ) ≤ δ * (n.choose 2 : ℝ) := by
  have hc' : 2*(c : ℝ) + n = ∑ i, (m i : ℝ)^2 := by exact_mod_cast hc
  rw [Nat.cast_choose_two]
  linarith only [hc', hq, mul_nonneg (sub_nonneg.mpr hd.le) (Nat.cast_nonneg (α := ℝ) n)]

private lemma layer_rate {d n e : ℕ} (m : Fin d → ℕ) {y ε : ℝ}
    (hl : (∏ i, (m i).factorial) ≤ e)
    (hr : (n.factorial : ℝ) / ((∏ i, (m i).factorial : ℕ) : ℝ) ≤ Real.exp (n * (y+ε))) :
    Real.exp ((n:ℝ)*(-y-ε)) ≤ (e:ℝ) / n.factorial := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hi := one_div_le_one_div_of_le (div_pos hf (factorial_prod_pos m)) hr
  rw [one_div_div, one_div, ← Real.exp_neg, ← mul_neg, show -(y+ε) = -y-ε by ring] at hi
  exact hi.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hf.le)

private lemma chain_rate {d n e : ℕ} (m : Fin d → ℕ) {y : ℝ}
    (hl : e * (∏ i, (m i).factorial) ≤ n.factorial)
    (hr : (n.factorial : ℝ) / ((∏ i, (m i).factorial : ℕ) : ℝ) ≤ y) :
    (e:ℝ) ≤ y := by
  apply le_trans _ hr
  rw [le_div_iff₀ (factorial_prod_pos m)]
  exact_mod_cast hl

/-- Successive antichain layers and disjoint chains attain the two
extremal exponential rates to any fixed positive tolerance. -/
theorem attain (H : Scalar.Profile h) (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ c e, Realizes n c e ∧ δ * (n.choose 2 : ℝ) ≤ c ∧
        Real.exp ((n:ℝ)*(-h (1-δ)-ε)) ≤ (e:ℝ)/n.factorial) ∧
      (∃ c e, Realizes n c e ∧ (c:ℝ) ≤ δ * (n.choose 2 : ℝ) ∧
        (e:ℝ) ≤ Real.exp ((n:ℝ)*(h δ+ε))) := by
  have hp : 1-δ ∈ Set.Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hd',sub_le_self _ hd.le⟩
  filter_upwards [rounded_law H hp he, rounded_law H ⟨hd,hd'.le⟩ he] with n h₁ h₂
  constructor
  · obtain ⟨d,m,hm,hq,hr⟩ := h₁
    obtain ⟨c,e,hpos,hc,hl⟩ := realizes_layers m hm
    exact ⟨c,e,hpos,layer_comparisons m hd hc hq,layer_rate m hl hr⟩
  · obtain ⟨d,m,hm,hq,hr⟩ := h₂
    obtain ⟨c,e,hpos,hc,hl⟩ := disjoint_chains m hm.symm
    exact ⟨c,e,hpos,disjoint_comparisons m hd' hc hq,chain_rate m hl hr⟩

end KiwiLean.P6a
