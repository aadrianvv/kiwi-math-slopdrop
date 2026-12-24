import KiwiLean.R398.CardySCPhase

/-!
# Constant tangent directions on the three arcs

The common phase is chosen for the third arc. The first and second
arcs have exactly one and two additional third-turns, respectively.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def base (b c : ℝ) := direction ((b+c)/3+3*π/2)
def weight (b c t : ℝ) := ‖integrand b c (direction t)‖

theorem base_unit (b c : ℝ) : ‖base b c‖ = 1 := unit _
theorem base_ne (b c : ℝ) : base b c ≠ 0 :=
  norm_ne_zero_iff.mp ((base_unit b c).trans_ne one_ne_zero)

variable {b c t : ℝ} {P : ℂ → ℂ}

theorem phase_sum {u v w : ℝ}
    (h₀ : limb 0 (direction t) = ↑(‖limb 0 (direction t)‖) * direction u)
    (h₁ : limb b (direction t) = ↑(‖limb b (direction t)‖) * direction v)
    (h₂ : limb c (direction t) = ↑(‖limb c (direction t)‖) * direction w) :
    integrand b c (direction t) * (direction t * Complex.I) =
      ↑(weight b c t) * direction (u+v+w+t+π/2) := by
  conv_lhs => rw [integrand,h₀,h₁,h₂]
  rw [weight,integrand,norm_mul,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    dir_add,dir_add,dir_add,dir_add,dir_quarter]
  ring

theorem Primitive.first (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Ioo (0:ℝ) b) :
    HasDerivAt (fun s => P (direction s)) (↑(weight b c t) * (base b c * τ)) t := by
  have x : t < 0+2*π := by linarith [ht.2,h.order,h.right]
  have y : c < t+2*π := by linarith [h.right,ht.1]
  have z : b < t+2*π := h.order.trans y
  have v := phase_sum (limb_past ht.1 x) (limb_future ht.2 z)
    (limb_future (ht.2.trans h.order) y)
  rw [show (0-t+π)/3+(b-t-π)/3+(c-t-π)/3+t+π/2 =
    ((b+c)/3+3*π/2)+2*π/3-2*π by ring,periodic.sub_eq,dir_add] at v
  rw [show base b c * τ = direction ((b+c)/3+3*π/2)*direction (2*π/3) from rfl,← v]
  exact p.slope (dir_ne ht.1 x) (dir_ne ht.2 z).symm (dir_ne (ht.2.trans h.order) y).symm

theorem Primitive.second (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Ioo b c) :
    HasDerivAt (fun s => P (direction s)) (↑(weight b c t) * (base b c * τ^2)) t := by
  have x : t < 0+2*π := by linarith [ht.2,h.right]
  have y : c < t+2*π := by linarith [h.right,ht.1,h.left]
  have z : t < b+2*π := by linarith [h.left]
  have l := h.left.trans ht.1
  have v := phase_sum (limb_past l x) (limb_past ht.1 z) (limb_future ht.2 y)
  rw [show (0-t+π)/3+(b-t+π)/3+(c-t-π)/3+t+π/2 =
    ((b+c)/3+3*π/2)+(2*π/3+2*π/3)-2*π by ring,periodic.sub_eq,dir_add,
    dir_add (2*π/3),← pow_two] at v
  rw [show base b c * τ^2 = direction ((b+c)/3+3*π/2)*direction (2*π/3)^2 from rfl,← v]
  exact p.slope (dir_ne l x) (dir_ne ht.1 z) (dir_ne ht.2 y).symm

theorem Primitive.third (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Ioo c (2*π)) :
    HasDerivAt (fun s => P (direction s)) (↑(weight b c t) * base b c) t := by
  have x : t < 0+2*π := by linarith [ht.2]
  have y : t < c+2*π := by linarith [h.left,h.order]
  have z : t < b+2*π := by linarith [h.left]
  have l := h.order.trans ht.1
  have o := h.left.trans l
  have v := phase_sum (limb_past o x) (limb_past l z) (limb_past ht.1 y)
  rw [show (0-t+π)/3+(b-t+π)/3+(c-t+π)/3+t+π/2 = (b+c)/3+3*π/2 by ring] at v
  rw [base,← v]
  exact p.slope (dir_ne o x) (dir_ne l z) (dir_ne ht.1 y)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
