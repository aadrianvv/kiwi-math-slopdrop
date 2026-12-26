import KiwiLean.R406.FactorGrowth

/-! Growth estimates for forming finite sums, differences and rotated products. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace OrderAtMost
variable {f g : ℂ → ℂ} {ρ : ℝ}

theorem one : OrderAtMost (fun _ => 1) ρ := by
  intro c _
  exact ⟨1,one_pos,fun z => by rw [norm_one]; exact Real.one_le_exp_iff.mpr (by positivity)⟩

theorem rotate (h : OrderAtMost f ρ) (u : ℂ) (un : ‖u‖ = 1) :
    OrderAtMost (fun z => f (u*z)) ρ := by
  intro c hc
  obtain ⟨M,p,b⟩ := h c hc
  exact ⟨M,p,fun z => by simpa only [norm_mul,un,one_mul] using b (u*z)⟩

theorem mul (h : OrderAtMost f ρ) (k : OrderAtMost g ρ) :
    OrderAtMost (fun z => f z * g z) ρ := by
  intro c hc
  obtain ⟨M,p,b⟩ := h c hc
  obtain ⟨N,q,a⟩ := k c hc
  refine ⟨M+N,add_pos p q,fun z => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (b z) (a z) (norm_nonneg _) (Real.exp_pos _).le

theorem pair {l : ℂ → ℂ} (h : OrderAtMost f ρ) (k : OrderAtMost g ρ)
    (bnd : ∀ z, ‖l z‖ ≤ ‖f z‖ + ‖g z‖) : OrderAtMost l ρ := by
  intro c hc
  obtain ⟨M,p,b⟩ := h c hc
  obtain ⟨N,q,a⟩ := k c hc
  refine ⟨M+N+1,by positivity,fun z => ?_⟩
  let T := 1 + ‖z‖^c
  have t : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have tp := zero_le_one.trans t
  have l1 : Real.exp (M*T) ≤ Real.exp ((M+N)*T) := by
    gcongr; exact le_add_of_nonneg_right q.le
  have l2 : Real.exp (N*T) ≤ Real.exp ((M+N)*T) := by
    gcongr; exact le_add_of_nonneg_left p.le
  refine (bnd z).trans ((add_le_add ((b z).trans l1) ((a z).trans l2)).trans ?_)
  rw [←mul_two,add_mul (M+N),one_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp T]) (Real.exp_pos _).le

theorem sub (h : OrderAtMost f ρ) (k : OrderAtMost g ρ) :
    OrderAtMost (fun z => f z - g z) ρ := h.pair k (fun _ => norm_sub_le _ _)

theorem add (h : OrderAtMost f ρ) (k : OrderAtMost g ρ) :
    OrderAtMost (fun z => f z + g z) ρ := h.pair k (fun _ => norm_add_le _ _)

theorem square (h : OrderAtMost f ρ) :
    OrderAtMost (fun z => f z ^ 2) ρ := by simpa only [sq] using h.mul h

end OrderAtMost
end KiwiLean.R406
