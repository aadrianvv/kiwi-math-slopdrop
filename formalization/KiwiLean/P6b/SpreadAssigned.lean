import Mathlib

/-! Accounting for a fixed finite set U of omitted vertices. The
assignment g is only for bounding the factorials and comparing
collision costs; it need not describe the actual graph edges. -/
namespace KiwiLean.P6b.Spread
open Finset Filter
open scoped Topology
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]

def assigned (g : U → I) (i : I) := (univ.filter (fun u ↦ g u = i)).card
def restore (g : U → I) (m : I → ℕ) (i : I) := m i + assigned g i

theorem assigned_sum (g : U → I) : ∑ i, assigned g i = Fintype.card U := by
  simpa [assigned] using (sum_fiberwise univ g (fun _ ↦ (1:ℕ)))

theorem assigned_linear (g : U → I) (v : I → ℝ) :
    ∑ i, (assigned g i:ℝ)*v i = ∑ u, v (g u) := by
  simpa only [assigned,sum_const,nsmul_eq_mul] using (sum_fiberwise' univ g v)

theorem assigned_product (g : U → I) (v : I → ℝ) :
    ∏ i, v i^assigned g i = ∏ u, v (g u) := by
  simpa only [assigned,prod_const] using (prod_fiberwise' univ g v)

theorem restore_sum (g : U → I) (m : I → ℕ) :
    ∑ i, restore g m i = (∑ i, m i)+Fintype.card U := by
  simp only [restore,sum_add_distrib,assigned_sum]

theorem restore_sq (g : U → I) (m : I → ℕ) :
    ∑ i, (restore g m i:ℝ)^2 = (∑ i, (m i:ℝ)^2) + 2*(∑ u, (m (g u):ℝ)) +
      ∑ i, (assigned g i:ℝ)^2 := by
  rw [← assigned_linear g (fun i ↦ (m i:ℝ)),mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [restore,Nat.cast_add]
  ring

def correction (g : U → I) (K : ℝ) (N : ℕ) (m : I → ℕ) (r : U → ℝ) :=
  (∑ u, (r u - (m (g u):ℝ)/N)) - (K + ∑ i, (assigned g i:ℝ)^2)/(2*(N:ℝ))

theorem restore_collision (g : U → I) {K x : ℝ} {N : ℕ} {m : I → ℕ} {r : U → ℝ}
    (hn : 0 < N)
    (hc : (∑ i, (m i:ℝ)^2) + 2*(N:ℝ)*(∑ u, r u) ≤ x*(N:ℝ)^2+K) :
    (∑ i, (restore g m i:ℝ)^2) + 2*(N:ℝ)*correction g K N m r ≤ x*(N:ℝ)^2 := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [restore_sq,correction,sum_sub_distrib,← sum_div,mul_sub,mul_sub,
    mul_div_cancel₀ _ (by positivity : 2*(N:ℝ) ≠ 0),mul_assoc 2 (N:ℝ) (_ / _),
    mul_div_cancel₀ _ hn'.ne']
  linarith only [hc]

variable {m : ℕ → I → ℕ} {N : ℕ → ℕ} {v : I → ℝ}

omit [Fintype I] in
theorem restore_masses (g : U → I) (hN : Tendsto N atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (v i))) (i : I) :
    Tendsto (fun j ↦ (restore g (m j) i:ℝ)/N j) atTop (𝓝 (v i)) := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  simpa only [restore,Nat.cast_add,add_div,add_zero] using
    (hm i).add (hn.const_div_atTop (assigned g i:ℝ))

theorem correction_limit (g : U → I) (K : ℝ) {r : ℕ → U → ℝ} {z : U → ℝ}
    (hN : Tendsto N atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ (m j i:ℝ)/N j) atTop (𝓝 (v i)))
    (hr : ∀ u, Tendsto (fun j ↦ r j u) atTop (𝓝 (z u))) :
    Tendsto (fun j ↦ correction g K (N j) (m j) (r j)) atTop
      (𝓝 (∑ u, (z u-v (g u)))) := by
  have hn : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hn' := hn.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have he := (tendsto_finsetSum univ (fun u _ ↦ (hr u).sub (hm (g u)))).sub
    (hn'.const_div_atTop (K + ∑ i, (assigned g i:ℝ)^2))
  rw [sub_zero] at he
  exact he

#print axioms restore_collision
#print axioms correction_limit
end
end KiwiLean.P6b.Spread
