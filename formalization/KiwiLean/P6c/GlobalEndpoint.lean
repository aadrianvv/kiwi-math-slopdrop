import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! Convexity, simplex coordinates, and quantitative endpoint selection
for the normalized Fishburn–Trotter sector objective. -/

namespace KiwiLean.P6c.Global
open Finset Filter
open scoped Topology
noncomputable section

variable {r : ℕ}

/- The sorted chamber uses decreasing degrees, hence increasing deficits.
The first tail index j is zero-based: j = 0 is the balanced endpoint. -/
def tailSize (j : Fin r) : ℕ := r - j.val

def good (j i : Fin r) : Bool := decide (j ≤ i)

def vertex (D : ℝ) (j i : Fin r) : ℝ :=
  if good j i then D / (tailSize j : ℝ) else 0

theorem tailSize_pos (j : Fin r) : 0 < tailSize j := Nat.sub_pos_of_lt j.isLt

theorem good_count (j : Fin r) :
    (∑ i, (if good j i then 1 else 0 : ℕ)) = tailSize j := by
  have H : univ.filter (fun i : Fin r ↦ good j i = true) = Ici j := by
    ext i
    simp [good]
  rw [← sum_filter, H, sum_const, Fin.card_Ici]
  simp [tailSize]

private def seen (σ : Equiv.Perm (Fin r)) (t : Fin r) : Finset (Fin r) :=
  (Iic t).image σ

private theorem seen_nonempty (σ : Equiv.Perm (Fin r)) (t : Fin r) :
    (seen σ t).Nonempty :=
  ⟨σ t, mem_image.mpr ⟨t, mem_Iic.mpr le_rfl, rfl⟩⟩

/-- Least degree index seen so far, hence a maximal degree in the prefix. -/
def pick (σ : Equiv.Perm (Fin r)) (t : Fin r) : Fin r :=
  (seen σ t).min' (seen_nonempty σ t)

theorem pick_mem (σ : Equiv.Perm (Fin r)) (t : Fin r) :
    ∃ i ≤ t, σ i = pick σ t := by
  obtain ⟨i, hi, he⟩ := mem_image.mp (show pick σ t ∈ seen σ t from
    Finset.min'_mem _ (seen_nonempty σ t))
  exact ⟨i, mem_Iic.mp hi, he⟩

theorem pick_le (σ : Equiv.Perm (Fin r)) (t i : Fin r) (hi : i ≤ t) :
    pick σ t ≤ σ i :=
  Finset.min'_le (seen σ t) _ (mem_image.mpr ⟨i, mem_Iic.mpr hi, rfl⟩)

theorem good_pick (j : Fin r) (σ : Equiv.Perm (Fin r)) (t : Fin r) :
    good j (pick σ t) = true ↔ ∀ i ≤ t, good j (σ i) = true := by
  simp only [good, decide_eq_true_eq]
  constructor
  · exact fun h i hi ↦ h.trans (pick_le σ t i hi)
  · intro h
    obtain ⟨i, hi, he⟩ := pick_mem σ t
    exact he ▸ h i hi

theorem vertex_sum (D : ℝ) (j : Fin r) : ∑ i, vertex D j i = D := by
  have H : univ.filter (fun i : Fin r ↦ good j i = true) = Ici j := by
    ext i
    simp [good]
  unfold vertex
  rw [← sum_filter, H, sum_const, nsmul_eq_mul, Fin.card_Ici]
  have hs : (0 : ℝ) < tailSize j := by exact_mod_cast tailSize_pos j
  change (tailSize j : ℝ) * (D / (tailSize j : ℝ)) = D
  field_simp

theorem vertex_bounds {D : ℝ} (hD : 0 < D) (hD' : D < 1) (j i : Fin r) :
    0 ≤ vertex D j i ∧ vertex D j i ≤ 1 := by
  unfold vertex
  split
  · have hs : (1 : ℝ) ≤ tailSize j := by exact_mod_cast tailSize_pos j
    exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < (tailSize j : ℝ))).mpr
      (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem vertex_mono {D : ℝ} (hD : 0 < D) (j : Fin r) : Monotone (vertex D j) := by
  intro i l hil
  simp only [vertex, good, decide_eq_true_eq]
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (h.trans hil)).elim
  · positivity
  · exact le_rfl

/-- Successive deficit increments, with a notional zero before the first one. -/
def jump (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if j.val = 0 then x j else x j - x ⟨j.val - 1, by omega⟩

def weight (D : ℝ) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  jump x j * (tailSize j : ℝ) / D

theorem weight_nonneg {D : ℝ} (hD : 0 < D) {x : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) (j : Fin r) :
    0 ≤ weight D x j := by
  have hj : 0 ≤ jump x j := by
    unfold jump
    split
    · exact hx j
    · exact sub_nonneg.mpr (hm (show (⟨j.val - 1, by omega⟩ : Fin r) ≤ j by
        exact Nat.sub_le _ _))
  unfold weight
  positivity

private theorem sum_jump (x : Fin r → ℝ) (i : Fin r) :
    ∑ j ∈ Iic i, jump x j = x i := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      have he : Iic (0 : Fin (n + 1)) = {0} := by
        ext j
        rw [mem_Iic, mem_singleton, Fin.ext_iff]
        change j.val ≤ 0 ↔ j.val = 0
        omega
      rw [he, sum_singleton]
      simp [jump]
    | succ i ih =>
      have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
        ext j
        rw [mem_Iic, mem_insert, mem_Iic, Fin.ext_iff]
        change j.val ≤ i.val + 1 ↔ j.val = i.val + 1 ∨ j.val ≤ i.val
        omega
      have hn : i.succ ∉ Iic i.castSucc := by
        rw [mem_Iic]
        change ¬i.val + 1 ≤ i.val
        omega
      have hj : jump x i.succ = x i.succ - x i.castSucc := by
        unfold jump
        rw [ite_eq_right (show i.succ.val ≠ 0 by simp)]
        rfl
      rw [he, sum_insert hn, ih, hj]
      ring

theorem reconstruct_coord {D : ℝ} (hD : 0 < D) (x : Fin r → ℝ) (i : Fin r) :
    ∑ j, weight D x j * vertex D j i = x i := by
  calc
    _ = ∑ j, if j ≤ i then jump x j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have hs : (0 : ℝ) < tailSize j := by exact_mod_cast tailSize_pos j
      simp only [weight, vertex, good, decide_eq_true_eq]
      split
      · field_simp
      · exact mul_zero _
    _ = x i := by
      have H : univ.filter (fun j : Fin r ↦ j ≤ i) = Iic i := by ext; simp
      rw [← sum_filter, H, sum_jump]

theorem reconstruct {D : ℝ} (hD : 0 < D) (x : Fin r → ℝ) :
    ∑ j, weight D x j • vertex D j = x := by
  funext i
  rw [Finset.sum_apply]
  exact reconstruct_coord hD x i

theorem weight_sum {D : ℝ} (hD : 0 < D) {x : Fin r → ℝ} (hs : ∑ i, x i = D) :
    ∑ j, weight D x j = 1 := by
  apply mul_right_cancel₀ hD.ne'
  calc
    _ = ∑ j, weight D x j * D := sum_mul _ _ _
    _ = ∑ j, ∑ i, weight D x j * vertex D j i := by
      simp_rw [← mul_sum, vertex_sum]
    _ = _ := by
      rw [sum_comm]
      simp_rw [reconstruct_coord hD x]
      rw [hs, one_mul]

/-- The vertex coefficients really are the unit vectors. -/
theorem weight_vertex {D : ℝ} (hD : 0 < D) (j l : Fin r) :
    weight D (vertex D j) l = if l = j then 1 else 0 := by
  have hpos : (0 : ℝ) < tailSize l := by exact_mod_cast tailSize_pos l
  have hj : jump (vertex D j) l =
      if l = j then D / (tailSize j : ℝ) else 0 := by
    simp only [jump, vertex, good, decide_eq_true_eq, Fin.le_def, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  rw [weight, hj]
  split
  · rename_i he
    subst j
    field_simp
  · simp

/-! The sector objective on the fixed sorted chamber. -/

def box (r : ℕ) : Set (Fin r → ℝ) := {x | ∀ i, x i ≤ 1}

theorem box_convex (r : ℕ) : Convex ℝ (box r) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]

def den (q : Fin r → Fin r) (N : ℝ) (x : Fin r → ℝ) (t : Fin r) : ℝ :=
  1 + ((t.val : ℝ) + 1) / N - x (q t)

def sector (q : Fin r → Fin r) (N : ℝ) (x : Fin r → ℝ) : ℝ :=
  ∏ t, (den q N x t)⁻¹

def score (p : Equiv.Perm (Fin r) → Fin r → Fin r) (N : ℝ) (x : Fin r → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin r), ∏ t : Fin r,
    (1 + ((t.val : ℝ) + 1) / N - x (p σ t))⁻¹) / (r.factorial : ℝ)

theorem den_pos (q : Fin r → Fin r) {N : ℝ} (hN : 0 < N)
    {x : Fin r → ℝ} (hx : x ∈ box r) (t : Fin r) : 0 < den q N x t := by
  have ht : 0 < ((t.val : ℝ) + 1) / N := by positivity
  unfold den
  linarith [hx (q t)]

private theorem sector_exp (q : Fin r → Fin r) {N : ℝ} (hN : 0 < N)
    {x : Fin r → ℝ} (hx : x ∈ box r) :
    sector q N x = Real.exp (-(∑ t, Real.log (den q N x t))) := by
  rw [sector, prod_inv_distrib, ← Real.log_prod (s := univ) (f := den q N x)
      (fun t _ ↦ (den_pos q hN hx t).ne'), Real.exp_neg,
    Real.exp_log (prod_pos (fun t _ ↦ den_pos q hN hx t))]

/-- Every factor has affine positive denominator on the chamber.
Use concavity of log on each denominator and then convexity of exp. -/
theorem sector_convex (q : Fin r → Fin r) {N : ℝ} (hN : 0 < N) :
    ConvexOn ℝ (box r) (sector q N) := by
  refine ⟨box_convex r, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [sector_exp q hN (box_convex r hx hy ha hb hab),
      sector_exp q hN hx, sector_exp q hN hy]
  refine le_trans ?_ (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  apply Real.exp_le_exp.mpr
  simp only [smul_eq_mul, mul_neg, ← neg_add, neg_le_neg_iff, mul_sum, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have he : den q N (a • x + b • y) t = a • den q N x t + b • den q N y t := by
    simp only [den, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub a _ _, mul_sub b _ _, sub_add_sub_comm, ← add_mul, hab, one_mul]
  rw [he]
  exact strictConcaveOn_log_Ioi.concaveOn.2
    (show den q N x t ∈ Set.Ioi 0 from den_pos q hN hx t)
    (show den q N y t ∈ Set.Ioi 0 from den_pos q hN hy t) ha hb hab

theorem score_convex (p : Equiv.Perm (Fin r) → Fin r → Fin r) {N : ℝ} (hN : 0 < N) :
    ConvexOn ℝ (box r) (score p N) := by
  refine ⟨box_convex r, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [score, smul_eq_mul, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun σ _ ↦ (sector_convex (p σ) hN).2 hx hy ha hb hab)

/-! All the endpoint comparisons below are quantitative, with explicit gap g. -/

def off (D : ℝ) (x : Fin r → ℝ) (k : Fin r) : ℝ :=
  ∑ j ∈ univ.erase k, weight D x j

theorem coord_le_off {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) (hs : ∑ i, x i = D)
    (k i : Fin r) : |x i - vertex D k i| ≤ off D x k := by
  have he : x i - vertex D k i =
      ∑ j, weight D x j * (vertex D j i - vertex D k i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_sum hD hs, one_mul,
      reconstruct_coord hD x]
  rw [he, ← Finset.sum_erase_add _ _ (mem_univ k), sub_self, mul_zero, add_zero]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold off
  apply Finset.sum_le_sum
  intro j _
  have hw := weight_nonneg hD hx hm j
  rw [abs_mul, abs_of_nonneg hw]
  apply mul_le_of_le_one_right hw
  obtain ⟨hj, hj'⟩ := vertex_bounds hD hD' j i
  obtain ⟨hk, hk'⟩ := vertex_bounds hD hD' k i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Jensen loses at least the vertex gap times the total off-winner mass.
No strict convexity, integer hull, or second-order expansion is needed. -/
theorem endpoint_penalty (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {N D g : ℝ} (hN : 0 < N) (hD : 0 < D) (hD' : D < 1)
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) (hs : ∑ i, x i = D)
    (k : Fin r) (gap : ∀ j, j ≠ k → score p N (vertex D j) + g ≤ score p N (vertex D k)) :
    score p N x + off D x k * g ≤ score p N (vertex D k) := by
  have H := (score_convex p hN).map_sum_le (t := univ) (w := weight D x)
    (p := vertex D) (fun j _ ↦ weight_nonneg hD hx hm j) (weight_sum hD hs)
    (fun j _ i ↦ (vertex_bounds hD hD' j i).2)
  rw [reconstruct hD x] at H
  simp only [smul_eq_mul] at H
  have hgap : off D x k * g ≤
      ∑ j, weight D x j * (score p N (vertex D k) - score p N (vertex D j)) := by
    rw [← Finset.sum_erase_add _ _ (mem_univ k), sub_self, mul_zero, add_zero, off, sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg hD hx hm j)
    linarith [gap j (mem_erase.mp hj).1]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_sum hD hs, one_mul] at hgap
  linarith

theorem localize (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {N D g C : ℝ} (hN : 0 < N) (hD : 0 < D) (hD' : D < 1) (hg : 0 < g)
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) (hs : ∑ i, x i = D)
    (k : Fin r) (gap : ∀ j, j ≠ k → score p N (vertex D j) + g ≤ score p N (vertex D k))
    (near : score p N (vertex D k) ≤ score p N x + C / N) :
    off D x k ≤ (C / g) / N ∧ ∀ i, |x i - vertex D k i| ≤ (C / g) / N := by
  have ho : off D x k ≤ (C / g) / N := by
    rw [div_right_comm, le_div_iff₀ hg]
    linarith [endpoint_penalty p hN hD hD' hx hm hs k gap]
  exact ⟨ho, fun i ↦ (coord_le_off hD hD' hx hm hs k i).trans ho⟩

theorem winning_vertex_unique (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {N D g : ℝ} (hN : 0 < N) (hD : 0 < D) (hD' : D < 1) (hg : 0 < g)
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) (hs : ∑ i, x i = D)
    (k : Fin r) (gap : ∀ j, j ≠ k → score p N (vertex D j) + g ≤ score p N (vertex D k))
    (best : score p N (vertex D k) ≤ score p N x) : x = vertex D k := by
  funext i
  have h := (localize p (C := 0) hN hD hD' hg hx hm hs k gap (by simpa using best)).2 i
  simp only [zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- A single gap valid at every sufficiently large N. Works equally on
the full sequence or on an admissible subsequence. -/
theorem eventual_gap {F : ℕ → Fin r → ℝ} {f : Fin r → ℝ} (k : Fin r)
    (ht : ∀ j, Tendsto (fun n ↦ F n j) atTop (𝓝 (f j)))
    (hw : ∀ j, j ≠ k → f j < f k) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n in atTop, ∀ j, j ≠ k → F n j + g ≤ F n k := by
  let G (j : Fin r) := if j = k then (1 : ℝ) else (f k - f j) / 2
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image univ G ⟨k, mem_univ _⟩
  refine ⟨G l, ?_, ?_⟩
  · unfold G
    split
    · norm_num
    · rename_i h
      linarith [hw l h]
  · rw [Filter.eventually_all]
    intro j
    by_cases hj : j = k
    · exact Filter.Eventually.of_forall (fun _ h ↦ False.elim (h hj))
    have hlt : G l < f k - f j := by
      have hh := hl j (mem_univ j)
      simp only [G, ite_eq_right hj] at hh ⊢
      linarith [hw j hj]
    filter_upwards [((ht k).sub (ht j)).eventually (lt_mem_nhds hlt)] with n hn
    intro _
    change G l < F n k - F n j at hn
    linarith

#print axioms sector_convex
#print axioms winning_vertex_unique
#print axioms localize
#print axioms eventual_gap
end
end KiwiLean.P6c.Global
