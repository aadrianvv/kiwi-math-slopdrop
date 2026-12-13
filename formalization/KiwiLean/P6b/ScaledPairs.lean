import KiwiLean.P6b.PairSweepTheorem

/-! Scale a simultaneous integer fiber. Different components may use
different real caps. It suffices that both ends of each selected edge
use the same cap. -/
namespace KiwiLean.P6b.Fibers
open Finset Filter
open scoped Topology Classical
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

private theorem unique_digit {a x y r s : ℕ} (hr : r < a) (hs : s < a)
    (he : a*x+r = a*y+s) : x = y ∧ r = s := by
  rcases lt_trichotomy x y with h|h|h
  · have H := Nat.mul_le_mul_left a (show x+1 ≤ y from h)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega
  · subst y
    exact ⟨rfl,Nat.add_left_cancel he⟩
  · have H := Nat.mul_le_mul_left a (show y+1 ≤ x from h)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega

private theorem dilate (F : SimpleGraph U) (C : U → ℕ) {L : ℕ}
    (hL : 0 < L) (hd : ∀ u, C u+2 ∣ L)
    (hC : ∀ u v, F.Adj u v → C u = C v)
    (S : Finset (U → ℕ)) (hc : ∀ z ∈ S, ∀ u, z u ≤ C u)
    (he : ∀ z ∈ S, ∀ u v, F.Adj u v → z u+z v ≤ C u) :
    (S.card:ℝ) ≤ ((pairGrid F L).card:ℝ)/(L:ℝ)^Fintype.card U * ∏ u, ((C u:ℝ)+2) := by
  let w (u : U) := L/(C u+2)
  have hw (u : U) : w u*(C u+2) = L := Nat.div_mul_cancel (hd u)
  let R := Fintype.piFinset (fun u ↦ range (w u))
  let pack := fun p : (U → ℕ) × (U → ℕ) ↦ fun u ↦ w u*p.1 u+p.2 u
  have hr {p} (hp : p ∈ S ×ˢ R) (u) : p.2 u < w u :=
    mem_range.mp (Fintype.mem_piFinset.mp (mem_product.mp hp).2 u)
  have hp {p} (h : p ∈ S ×ˢ R) (u) : pack p u ≤ w u*(p.1 u+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left (hr h u).le _
  have hcard : (S ×ˢ R).card ≤ (pairGrid F L).card := by
    refine card_le_card_of_injOn pack ?_ ?_
    · intro p h
      change p ∈ S ×ˢ R at h
      change pack p ∈ pairGrid F L
      rw [mem_pairGrid]
      constructor
      · intro u
        exact (hp h u).trans ((Nat.mul_le_mul_left _
          (Nat.add_le_add (hc _ (mem_product.mp h).1 u) (by decide : 1 ≤ 2))).trans_eq (hw u))
      · intro u v huv
        refine (add_le_add (hp h u) (hp h v)).trans ?_
        have h' : w v = w u := by unfold w; rw [hC u v huv]
        rw [h',← Nat.mul_add]
        have hsum := he _ (mem_product.mp h).1 u v huv
        exact (Nat.mul_le_mul_left _ (show p.1 u+1+(p.1 v+1) ≤ C u+2 by omega)).trans_eq (hw u)
    · intro x hx y hy hxy
      have H (v) : x.1 v = y.1 v ∧ x.2 v = y.2 v :=
        unique_digit (hr hx v) (hr hy v) (congrFun hxy v)
      exact Prod.ext (funext fun v ↦ (H v).1) (funext fun v ↦ (H v).2)
  have hh := Nat.mul_le_mul_right (∏ u, (C u+2)) hcard
  simp only [card_product,R,Fintype.card_piFinset,card_range,mul_assoc,← prod_mul_distrib,
    hw,prod_const,card_univ] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

def scale (c : U → ℝ) (K : ℕ) : ℕ :=
  (K+1) * ∏ u, (⌊c u*K⌋₊+2)

omit [DecidableEq U] in
theorem scale_atTop (c : U → ℝ) : Tendsto (scale c) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [eventually_ge_atTop M] with K hK
  unfold scale
  exact hK.trans ((Nat.le_succ K).trans
    (Nat.le_mul_of_pos_right _ (prod_pos fun _ _ ↦ by omega)))

theorem scaled_pairs (F : SimpleGraph U) (c : U → ℝ) (hn : ∀ u, 0 ≤ c u)
    (hC : ∀ u v, F.Adj u v → c u = c v) {K : ℕ} (hK : 0 < K)
    (S : Finset (U → ℕ)) (hc : ∀ z ∈ S, ∀ u, (z u:ℝ) ≤ c u*K)
    (he : ∀ z ∈ S, ∀ u v, F.Adj u v → (z u:ℝ)+z v ≤ c u*K) :
    (S.card:ℝ)/(K:ℝ)^Fintype.card U ≤
      ((pairGrid F (scale c K)).card:ℝ)/(scale c K:ℝ)^Fintype.card U *
        ∏ u, (c u+2/K) := by
  let C (u : U) := ⌊c u*K⌋₊
  have hpos : 0 < scale c K :=
    Nat.mul_pos (Nat.succ_pos _) (prod_pos fun _ _ ↦ by omega)
  have hh := dilate F C hpos
    (fun u ↦ dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ u)) _)
    (fun u v huv ↦ by unfold C; rw [hC u v huv]) S
    (fun z hz u ↦ Nat.le_floor (hc z hz u))
    (fun z hz u v huv ↦ Nat.le_floor (by rw [Nat.cast_add]; exact he z hz u v huv))
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : (K:ℝ)^Fintype.card U = ∏ _u : U, (K:ℝ) := by simp
  rw [h,← prod_div_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦ ?_
  rw [add_div]
  exact add_le_add ((div_le_iff₀ (by positivity)).mpr
    (Nat.floor_le (mul_nonneg (hn _) (Nat.cast_nonneg _)))) le_rfl

#print axioms scaled_pairs
end
end KiwiLean.P6b.Fibers
