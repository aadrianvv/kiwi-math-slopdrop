import KiwiLean.R412.FoldTracks
import KiwiLean.R412.AnchorOverlap

/-!
# R412: the unit window bound at the specified value of K

The graph inverse inequality at distance five, one-dimensional
fold tracks and local geodesic anchor classes are the remaining
geometric inputs. Neither an expected load bound nor a terminal
ordering is assumed.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

def loadBudget (b Δ W D : ℝ) := 10^14*(b+1)^8*Δ^2*W*D

variable {b Δ W D : ℝ} {R : ℕ}

theorem load_budget {u : ℝ} (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) (hw : 1 ≤ W)
    (hd : 1 ≤ D) (hr : (R:ℝ) = 100*Δ*D) (hu : u ≤ b) :
    100*b*Δ * (1 + W*(3*u*(2*R+D))) ≤ loadBudget b Δ W D / (100*b) := by
  have hb' := zero_lt_one.trans_le hb
  have hΔ' := zero_lt_one.trans_le hΔ
  have hw' := zero_lt_one.trans_le hw
  have hd' := zero_lt_one.trans_le hd
  have h1 : 1 ≤ b*Δ*W*D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb hΔ) hw) hd
  have hl : 3*u*(2*R+D) ≤ 3*b*(201*Δ*D) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    rw [hr]
    linarith [mul_le_mul_of_nonneg_right hΔ hd'.le]
  have h2 : 1 + W*(3*u*(2*R+D)) ≤ 604*b*Δ*W*D := by
    linarith [mul_le_mul_of_nonneg_left hl hw'.le]
  have h3 : b^3 ≤ (b+1)^8 :=
    (pow_le_pow_left₀ hb'.le (show b ≤ b+1 by linarith) 3).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  apply (le_div_iff₀ (by positivity : 0 < 100*b)).mpr
  calc
    _ ≤ 100*b*Δ*(604*b*Δ*W*D)*(100*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = 6040000*b^3*Δ^2*W*D := by ring
    _ ≤ loadBudget b Δ W D := by
      unfold loadBudget
      gcongr
      norm_num

variable {X J I Y U E P : Type*} [Fintype X] [Fintype I] [Fintype J] [Fintype U]
  [Fintype P] [MetricSpace Y] {G : SimpleGraph X} {o : J → X} {L : I → SimpleGraph X}
  {F : Interpolation G Y} {T : Host Y E}

theorem sample_diameter (hΔ : 1 ≤ Δ) (hd : 1 ≤ D) (hr : (R:ℝ) = 100*Δ*D)
    (hl : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D) (y : Y) :
    ∀ x ∈ samples F y, ∀ z ∈ samples F y, G.dist x z ≤ R := by
  intro x hx z hz
  have he := dist_triangle (F.send x) y (F.send z)
  rw [dist_comm y] at he
  have ht := hl x z (by linarith [(mem_filter.mp hx).2,(mem_filter.mp hz).2])
  have hu : gd G x z ≤ R := ht.trans (by
    rw [hr]
    linarith [mul_le_mul_of_nonneg_right hΔ (by linarith : 0 ≤ D)])
  unfold gd at hu
  exact_mod_cast hu

theorem TreeList.window [Nonempty I] (H : TreeList G L W)
    (hg : G.Connected) (A : AnchorClasses G o R D P) (V : Tracks F T D U)
    (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) (hw : 1 ≤ W) (hd : 1 ≤ D)
    (hr : (R:ℝ) = 100*Δ*D) (hu : (Fintype.card U:ℝ) ≤ b)
    (hp : (Fintype.card P:ℝ) ≤ 4*b)
    (hl : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D) :
    F.window (treeLabels G o L R) (loadBudget b Δ W D / (100*b)) := by
  intro y
  have hd' := zero_lt_one.trans_le hd
  have ha := A.overlap hg hd' hΔ hr hp
  have ht := (V.pieces hd'.le y).tour hd'.le
  have he := H.load hg (show 0 ≤ W by linarith) (by positivity) ha
    (sample_diameter hΔ hd hr hl y) (fun j => ht (o j) R)
  refine le_trans ?_ (he.trans (load_budget hb hΔ hw hd hr hu))
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hm
    obtain ⟨h, x, hx, hy⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h,x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  · exact fun i hi _ => (treeLabels G o L R).nonnegative _ (mem_filter.mp hi).1

end KiwiLean.R412.Routing
