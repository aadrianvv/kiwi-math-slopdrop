import KiwiLean.P6b.SpreadAssigned

/-! The factorial change from restoring finitely many assigned
vertices cancels the limiting fiber scales. -/
namespace KiwiLean.P6b.Spread
open Finset Filter
open scoped Topology
noncomputable section

private theorem fixed_rise {b N : ℕ → ℕ} {a : ℝ} (k : ℕ)
    (hN : Tendsto N atTop atTop)
    (hb : Tendsto (fun j ↦ (b j:ℝ)/N j) atTop (𝓝 a)) :
    Tendsto (fun j ↦ (((b j+k).factorial:ℝ)/(b j).factorial)/(N j:ℝ)^k)
      atTop (𝓝 (a^k)) := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  induction k with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have h₁ := hb.add (hn.const_div_atTop ((k:ℝ)+1))
    rw [add_zero] at h₁
    rw [pow_succ]
    refine (ih.mul h₁).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with j hj
    rw [pow_succ,← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    field_simp
    ring

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]

def productWeight (m : I → ℕ) (n : ℕ) :=
  (∏ i, ((m i).factorial:ℝ))/n.factorial

private theorem restored_ratio (g : U → I) (m : I → ℕ) (n N : ℕ)
    (hn : 0 < N) (hs : n+Fintype.card U = N) :
    (∏ i, (((m i+assigned g i).factorial:ℝ)/(m i).factorial)/(N:ℝ)^assigned g i) /
      ((((n+Fintype.card U).factorial:ℝ)/n.factorial)/(N:ℝ)^Fintype.card U) =
      productWeight (restore g m) N / productWeight m n := by
  rw [prod_div_distrib,prod_div_distrib,prod_pow_eq_pow_sum,assigned_sum,hs]
  unfold productWeight restore
  have hp : (0:ℝ) < ∏ i, ((m i).factorial:ℝ) := prod_pos fun i _ ↦ by positivity
  field_simp

theorem restore_ratio (g : U → I) {m : ℕ → I → ℕ} {N n : ℕ → ℕ} {v : I → ℝ}
    (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ j in atTop, n j+Fintype.card U = N j)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (v i))) :
    Tendsto (fun j ↦ productWeight (restore g (m j)) (N j) / productWeight (m j) (n j))
      atTop (𝓝 (∏ u, v (g u))) := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₁ : Tendsto (fun j ↦ (n j:ℝ)/N j) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
      (hn.const_div_atTop (Fintype.card U:ℝ))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hs,hn.eventually (eventually_gt_atTop 0)] with j hj hp
    have he : (n j:ℝ) + Fintype.card U = N j := by exact_mod_cast hj
    rw [← div_self hp.ne',← sub_div,show (N j:ℝ)-Fintype.card U = n j by linarith]
  have h₂ := fixed_rise (Fintype.card U) hN h₁
  rw [one_pow] at h₂
  have h₃ := tendsto_finsetProd univ (fun i _ ↦
    fixed_rise (b := fun j ↦ m j i) (assigned g i) hN (hm i))
  have hh := h₃.div h₂ one_ne_zero
  rw [div_one,assigned_product] at hh
  refine hh.congr' ?_
  filter_upwards [hs,hN.eventually (eventually_gt_atTop 0)] with j hj hp
  exact restored_ratio g (m j) (n j) (N j) hp hj

#print axioms restore_ratio
end
end KiwiLean.P6b.Spread
