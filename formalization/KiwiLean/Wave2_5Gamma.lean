import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-! Wave 2.5. Exact expansion of the unnormalized Bakry–Émery form on a
regular simple graph. The center is translated to zero. -/
namespace KiwiLean.Wave2_5Gamma

open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def L (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f y - f x)

noncomputable def Gamma (f g : V → ℝ) (x : V) : ℝ :=
  (L G (fun y => f y*g y) x - f x*L G g x - g x*L G f x)/2

noncomputable def Gamma2 (f : V → ℝ) (x : V) : ℝ :=
  (L G (Gamma G f f) x - 2*Gamma G f (L G f) x)/2

private lemma lap_closed (d : ℕ) (reg : G.IsRegularOfDegree d) (f : V → ℝ) (x : V) :
    L G f x = (∑ y ∈ G.neighborFinset x, f y) - d*f x := by
  unfold L
  have hc : (G.neighborFinset x).card = d := reg x
  simp [sum_sub_distrib,hc,nsmul_eq_mul]

theorem gamma_edges (f g : V → ℝ) (x : V) :
    Gamma G f g x = (∑ y ∈ G.neighborFinset x, (f y-f x)*(g y-g x))/2 := by
  unfold Gamma L
  congr 1
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  ring

private lemma expand_square_sum (d : ℕ) (reg : G.IsRegularOfDegree d) (f : V → ℝ) (y : V) :
    (∑ z ∈ G.neighborFinset y, (f z - f y)^2) =
      (∑ z ∈ G.neighborFinset y, (f z)^2) -
      2 * f y * (∑ z ∈ G.neighborFinset y, f z) + d*(f y)^2 := by
  calc
    _ = ∑ z ∈ G.neighborFinset y, ((f z)^2 - (2*f y)*f z + (f y)^2) := by
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by
      have hc : (G.neighborFinset y).card = d := reg y
      simp [sum_add_distrib,sum_sub_distrib, ← mul_sum,hc,nsmul_eq_mul]

/-- At the center x, the two-step polynomial has exactly the coefficients
used to eliminate the second-sphere variables in the curvature certificate. -/
theorem gamma2_expansion (d : ℕ) (reg : G.IsRegularOfDegree d)
    (f : V → ℝ) (x : V) (fx : f x = 0) :
    Gamma2 G f x =
      (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, (f z)^2)/4 -
      (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, f y*f z) +
      (d:ℝ)/2*(∑ y ∈ G.neighborFinset x, (f y)^2) +
      (∑ y ∈ G.neighborFinset x, f y)^2/2 := by
  let N := G.neighborFinset x
  let q (y : V) := ∑ z ∈ G.neighborFinset y, (f z)^2
  let s (y : V) := ∑ z ∈ G.neighborFinset y, f z
  have ha (y : V) : Gamma G f f y = (q y - 2*f y*s y + d*(f y)^2)/2 := by
    rw [gamma_edges]
    simp_rw [← pow_two]
    exact congrArg (fun r : ℝ => r/2) (expand_square_sum G d reg f y)
  have hc : Gamma G f f x = q x/2 := by simp [ha,fx]
  have hL : L G (Gamma G f f) x =
      ((∑ y ∈ N, q y) - 2*(∑ y ∈ N, f y*s y) + d*q x)/2 - d*(q x/2) := by
    rw [lap_closed G d reg, hc]
    change (∑ y ∈ N, Gamma G f f y) - _ = _
    simp_rw [ha,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_assoc (2:ℝ),← mul_sum]
    rfl
  have hG : Gamma G f (L G f) x =
      ((∑ y ∈ N, f y*s y) - d*q x - (s x)^2)/2 := by
    rw [gamma_edges]
    change (∑ y ∈ N, (f y-f x)*(L G f y-L G f x))/2 = _
    simp only [fx,sub_zero]
    simp_rw [lap_closed G d reg,fx,mul_zero,sub_zero]
    change (∑ y ∈ N, f y*(s y - d*f y-s x))/2 = _
    simp_rw [mul_sub,sum_sub_distrib]
    congr 1
    have e : (∑ y ∈ N, f y*((d:ℝ)*f y)) = (d:ℝ)*q x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    have b : (∑ y ∈ N, f y*s x) = (s x)^2 := by rw [← sum_mul]; ring
    rw [e,b]
  have hm : (∑ y ∈ N, f y*s y) =
      (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, f y*f z) := by
    apply sum_congr rfl
    intro y _
    exact mul_sum _ _ _
  rw [Gamma2,hL,hG]
  rw [← hm]
  unfold q s
  ring

#print axioms gamma_edges
#print axioms gamma2_expansion

/-- Translation of the test function does not change the graph Laplacian. -/
theorem lap_shift (f : V → ℝ) (c : ℝ) (x : V) :
    L G (fun y => f y - c) x = L G f x := by
  unfold L
  apply sum_congr rfl
  intro y _
  ring

theorem gamma_shift_left (f g : V → ℝ) (c : ℝ) (x : V) :
    Gamma G (fun y => f y-c) g x = Gamma G f g x := by
  rw [gamma_edges, gamma_edges]
  congr 1
  apply sum_congr rfl
  intro y _
  ring

theorem gamma_shift_right (f g : V → ℝ) (c : ℝ) (x : V) :
    Gamma G f (fun y => g y-c) x = Gamma G f g x := by
  rw [gamma_edges, gamma_edges]
  congr 1
  apply sum_congr rfl
  intro y _
  ring

theorem gamma2_shift (f : V → ℝ) (c : ℝ) (x : V) :
    Gamma2 G (fun y => f y-c) x = Gamma2 G f x := by
  unfold Gamma2
  have e : L G (fun y => f y-c) = L G f := funext (lap_shift G f c)
  have eg : Gamma G (fun y => f y-c) (fun y => f y-c) = Gamma G f f := by
    funext y
    rw [gamma_shift_left, gamma_shift_right]
  rw [eg,e,gamma_shift_left]

/-- Neighboring intermediates on directed two-step walks from x to z. -/
def mids (x z : V) : Finset V :=
  (G.neighborFinset x).filter fun y => G.Adj y z

noncomputable def targetEnergy (f : V → ℝ) (x z : V) : ℝ :=
  ((mids G x z).card : ℝ) * (f z)^2 / 4 -
    (∑ y ∈ mids G x z, f y) * f z

noncomputable def eliminated (f : V → ℝ) (x z : V) : ℝ :=
  - (∑ y ∈ mids G x z, f y)^2 / ((mids G x z).card : ℝ)

theorem targetEnergy_ge (f : V → ℝ) (x z : V) :
    eliminated G f x z ≤ targetEnergy G f x z := by
  let N := mids G x z
  let c : ℝ := N.card
  let s := ∑ y ∈ N, f y
  change -s^2/c ≤ c*(f z)^2/4-s*f z
  by_cases h : N = ∅
  · simp [c,s,h]
  · have hc : 0 < c := by
      change (0 : ℝ) < (N.card : ℝ)
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    apply (div_le_iff₀ hc).mpr
    nlinarith [sq_nonneg (c*f z/2-s)]

/-- The two-hop part regroups by endpoint rather than intermediate vertex. -/
theorem twoHop_by_target (x : V) (f : V → ℝ) :
    (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y,
      ((f z)^2/4 - f y*f z)) = ∑ z : V, targetEnergy G f x z := by
  classical
  calc
    _ = ∑ y ∈ G.neighborFinset x, ∑ z : V,
        if G.Adj y z then ((f z)^2/4 - f y*f z) else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter]
      change (∑ y ∈ mids G x z, ((f z)^2/4 - f y*f z)) = _
      unfold targetEnergy
      rw [sum_sub_distrib, ← sum_mul]
      simp only [sum_const,nsmul_eq_mul]
      ring

#print axioms gamma2_shift
#print axioms targetEnergy_ge
#print axioms twoHop_by_target

theorem gamma2_by_target (d : ℕ) (reg : G.IsRegularOfDegree d)
    (f : V → ℝ) (x : V) (fx : f x = 0) :
    Gamma2 G f x =
      (∑ z : V, targetEnergy G f x z) +
      (d:ℝ)/2*(∑ y ∈ G.neighborFinset x, (f y)^2) +
      (∑ y ∈ G.neighborFinset x, f y)^2/2 := by
  rw [gamma2_expansion G d reg f x fx, ← twoHop_by_target]
  simp_rw [sum_sub_distrib, sum_div]

/-- On a regular graph, the Laplacian and the first and second carré du
champ operators normalize by degree to powers one, one and two. -/
noncomputable def Lnorm (d : ℝ) (f : V → ℝ) (x : V) : ℝ := L G f x / d

noncomputable def GammaNorm (d : ℝ) (f g : V → ℝ) (x : V) : ℝ :=
  (Lnorm G d (fun y => f y*g y) x - f x*Lnorm G d g x - g x*Lnorm G d f x)/2

noncomputable def Gamma2Norm (d : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (Lnorm G d (GammaNorm G d f f) x - 2*GammaNorm G d f (Lnorm G d f) x)/2

theorem gammaNorm_scale (d : ℝ) (f g : V → ℝ) (x : V) :
    GammaNorm G d f g x = Gamma G f g x / d := by
  unfold GammaNorm Gamma Lnorm
  ring

private theorem lap_div (d : ℝ) (f : V → ℝ) (x : V) :
    L G (fun y => f y/d) x = L G f x / d := by
  simp only [L, sum_div, sub_div]

private theorem gamma_div_right (d : ℝ) (f g : V → ℝ) (x : V) :
    Gamma G f (fun y => g y/d) x = Gamma G f g x / d := by
  rw [gamma_edges, gamma_edges]
  rw [div_right_comm _ 2 d]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  ring

theorem gamma2Norm_scale (d : ℝ) (f : V → ℝ) (x : V) :
    Gamma2Norm G d f x = Gamma2 G f x / d^2 := by
  have eg : GammaNorm G d f f = fun y => Gamma G f f y / d := funext (gammaNorm_scale G d f f)
  unfold Gamma2Norm
  rw [eg, gammaNorm_scale]
  change ((L G (fun y => Gamma G f f y / d) x / d) - 2 *
    (Gamma G f (fun y => L G f y/d) x/d))/2 = _
  rw [lap_div, gamma_div_right]
  unfold Gamma2
  ring

#print axioms gamma2_by_target
#print axioms gamma2Norm_scale

end KiwiLean.Wave2_5Gamma
