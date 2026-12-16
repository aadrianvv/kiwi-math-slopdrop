import KiwiLean.R398.CardySchwarzChristoffel
import KiwiLean.R398.CardyThreeLines

/-!
# Comparing a corrected observable with the equilateral model

The input gives proximity to fixed side lines, not proximity to the
Schwarz–Christoffel map. At one interior anchor two incident lines
are available. Their transverse directions identify the vertex.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def inner (s t : ℝ) : ℂ := ↑(1-s:ℝ) * direction t

structure Comparison (z : Triple) (H : ℂ → ℂ) (p B η δ s : ℝ) : Prop where
  regular : DiffContOnCl ℂ H (ball 0 1)
  bounded : ∀ w ∈ sphere (0:ℂ) 1, ‖H w‖ ≤ B
  sides : ∀ (i : ℕ) (t : ℝ), Arc z i t → ∃ r : ℝ, ‖H (direction t)-side i r‖ ≤ η
  left : ∃ r : ℝ, ‖H (inner s 0)-side 0 r‖ ≤ δ
  right : ∃ r : ℝ, ‖H (inner s 0)-side 1 r‖ ≤ δ
  crossing : ‖H (inner s (z 2))-(1+↑p*(τ-1))‖ ≤ δ

variable {z : Triple} {H F : ℂ → ℂ} {p B η δ s : ℝ}

theorem inner_norm (hs : s ≤ 1) (t : ℝ) :
    inner s t ∈ closedBall (0:ℂ) (1-s) := by
  rw [mem_closedBall,dist_zero_right,inner,norm_mul,unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)]

theorem inner_dist (hs : 0 ≤ s) (t : ℝ) : dist (inner s t) (direction t) = s := by
  rw [dist_eq_norm,inner,Complex.ofReal_sub,Complex.ofReal_one,
    show (1-(s:ℂ))*direction t-direction t = -(s:ℂ)*direction t by ring,
    norm_mul,unit,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]

theorem Solution.radial (f : Solution z F) (hs : s ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    ‖F (inner s t)-F (direction t)‖ ≤ holderConstant*s^(1/3:ℝ) := by
  have cmp := f.holder _ (closedBall_subset_closedBall (sub_le_self 1 hs.1.le)
    (inner_norm hs.2 t)) _ (mem_circle t)
  rwa [inner_dist hs.1.le,dist_eq_norm] at cmp

theorem Comparison.by_line (a : Comparison z H p B η δ s) (f : Solution z F)
    (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) :
    ∃ (i : ℕ) (r : ℝ), ‖(H w-F w)-(r:ℂ)*(τ^i*(τ-1))‖ ≤ η := by
  have arc := image_circleMap_Ioc (0:ℂ) 1
  rw [abs_one] at arc
  obtain ⟨t,ht,rfl⟩ := (show w ∈ direction '' Ioc (0:ℝ) (2*π) from arc.symm ▸ hw)
  obtain ⟨i,hi⟩ := arc_cover z (Ioc_subset_Icc_self ht)
  obtain ⟨r,hr⟩ := a.sides i t hi
  obtain ⟨u,hu⟩ := f.sides i t hi
  refine ⟨i,r-u,?_⟩
  rw [hu,Complex.ofReal_sub,
    show (H (direction t)-side i u)-((r:ℂ)-u)*(τ^i*(τ-1)) = H (direction t)-side i r by
      unfold side;ring]
  exact hr

theorem Comparison.bound (a : Comparison z H p B η δ s) (f : Solution z F)
    (w : ℂ) (hw : w ∈ sphere (0:ℂ) 1) :
    ‖H w-F w‖ ≤ B + (1+holderConstant) :=
  (norm_sub_le _ _).trans (add_le_add (a.bounded w hw) (f.bounded w (sphere_subset_closedBall hw)))

def incidence := 1 + 2 / τ.im

theorem incidence_pos : 0 < incidence := add_pos zero_lt_one (div_pos (by norm_num) tau_im)

theorem chord_pos : 0 < ‖τ-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr tau_ne)

theorem two_sides {v : ℂ} {r u : ℝ} (l : ‖v-side 0 r‖ ≤ δ) (k : ‖v-side 1 u‖ ≤ δ) :
    ‖v-τ‖ ≤ incidence * δ := by
  let y := (v-τ)/(τ-1)
  have dn := sub_ne_zero.mpr tau_ne
  have x : ‖y - (u:ℂ)*τ‖ ≤ δ/‖τ-1‖ := by
    rw [show y - (u:ℂ)*τ = (v-side 1 u)/(τ-1) by
      unfold y side;rw [pow_one];field_simp;ring,norm_div]
    exact div_le_div_of_nonneg_right k chord_pos.le
  have w : ‖y - (↑(r-1:ℝ))*1‖ ≤ δ/‖τ-1‖ := by
    rw [show y - (↑(r-1:ℝ))*1 = (v-side 0 r)/(τ-1) by
      unfold y side;rw [pow_zero,Complex.ofReal_sub,Complex.ofReal_one];field_simp;ring,norm_div]
    exact div_le_div_of_nonneg_right l chord_pos.le
  have out := norm_le_of_near_two_lines tau_unit norm_one
    (by rw [div_one,abs_of_pos tau_im];exact tau_im) x w
  rw [div_one,abs_of_pos tau_im,show ‖y‖ = ‖v-τ‖/‖τ-1‖ from norm_div _ _,
    div_le_iff₀ chord_pos] at out
  exact out.trans_eq (by unfold incidence;field_simp [chord_pos])

theorem Comparison.anchor (a : Comparison z H p B η δ s) (f : Solution z F)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    ‖H (inner s 0)-F (inner s 0)‖ ≤ incidence*δ + holderConstant*s^(1/3:ℝ) := by
  obtain ⟨r,hr⟩ := a.left
  obtain ⟨u,hu⟩ := a.right
  have q := f.radial hs 0
  rw [f.vertex_A,norm_sub_rev] at q
  exact (norm_sub_le_norm_sub_add_norm_sub _ τ _).trans (add_le_add (two_sides hr hu) q)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
