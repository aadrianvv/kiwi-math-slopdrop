import KiwiLean.R412.GammaLoad

/-!
# R412: the contribution of profiles on one unwrapped interval

Charge a large observed oscillation to a varying profile. The sum
uses the smaller of the actual diameter estimate and the full signed
range, keeping the dependence on the number of varying profiles local.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X J I : Type*} [Fintype J]

namespace Threshold

theorem osc_mono {F S : Finset X} (h : F ⊆ S) (f : X → ℝ) :
    oscillation F f ≤ oscillation S f :=
  osc_le (osc_nonnegative _ _) fun _ hx _ hy => sub_le_osc f (h hx) (h hy)

theorem osc_pos_nonempty {F : Finset X} {f : X → ℝ} (h : 0 < oscillation F f) :
    F.Nonempty := by
  by_contra hn
  simp [oscillation,hn] at h

theorem abs_le_osc {F : Finset X} {x y : X} (f : X → ℝ) (hx : x ∈ F) (hy : y ∈ F) :
    |f x - f y| ≤ oscillation F f :=
  abs_sub_le_iff.mpr ⟨sub_le_osc f hx hy, sub_le_osc f hy hx⟩

end Threshold

namespace Net

def varying (N : Net X J) (S : Finset X) : Finset J :=
  univ.filter fun j => 0 < oscillation S (N.beta j)

theorem osc_charge (N : Net X J) {F S : Finset X} (h : F ⊆ S) {R : ℝ} (hr : 0 < R)
    (hc : ∃ j, R ≤ oscillation F (N.beta j)) :
    R ≤ ∑ j ∈ N.varying S, oscillation F (N.beta j) := by
  obtain ⟨j,hj⟩ := hc
  have hm : j ∈ N.varying S := mem_filter.mpr ⟨mem_univ _,hr.trans_le (hj.trans (osc_mono h _))⟩
  exact hj.trans (single_le_sum (f := fun k => oscillation F (N.beta k))
    (fun _ _ => osc_nonnegative _ _) hm)

theorem normalized_charge (N : Net X J) {F : Finset X} {R : ℝ} (hr : 0 < R)
    (hc : ((N.varying F).card : ℝ) ≤ N.norm) (ho : R ≤ oscillation F N.gamma) :
    ∃ j, R ≤ oscillation F (N.beta j) := by
  by_contra! h
  have ht := (mul_le_mul_of_nonneg_right ho N.norm_pos.le).trans (N.osc_gamma F)
  have he : ∑ j, oscillation F (N.beta j) =
      ∑ j ∈ N.varying F, oscillation F (N.beta j) := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro j _ hj
    exact le_antisymm (le_of_not_gt fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩))
      (osc_nonnegative _ _)
  rw [he] at ht
  have hn : (N.varying F).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at ht
    exact (mul_pos hr N.norm_pos).not_ge ht
  have hl := sum_lt_sum_of_nonempty hn (fun j _ => h j)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hl
  exact hl.not_ge ((mul_le_mul_of_nonneg_left hc hr.le).trans ht)

end Net

namespace Threshold.Family

variable (A : Family I X) (W : RawNet X J) {s ε K : ℝ}

omit [Fintype J] in
theorem net_range (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) (S : Finset X) (j : J) :
    oscillation S ((A.net W hs he K).beta j) ≤ s * ε / 5 := by
  let D := A.marking W.left (W.value j)
  apply osc_le (by positivity)
  intro x _ y _
  exact (sub_le_self _ (D.beta_range hs he K (W.value j y)).1).trans
    (D.beta_range hs he K (W.value j x)).2

theorem window_charge (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 ≤ K) {U : Finset I}
    {S : Finset X} {R D : ℝ} (hr : 0 < R)
    (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, A.points i ⊆ S)
    (hc : ∀ i ∈ U, ∃ j, R ≤ oscillation (A.points i) ((A.net W hs he K).beta j))
    (hd : ∀ j, oscillation S ((A.net W hs he K).beta j) ≤ D) :
    let N := A.net W hs he K
    (∑ i ∈ U, A.mass i) * R ≤ (N.varying S).card * (100*K/ε * min D (s*ε/5)) := by
  let N := A.net W hs he K
  have hn (i : I) (hi : i ∈ U) : (A.points i).Nonempty := by
    obtain ⟨j,hj⟩ := hc i hi
    exact osc_pos_nonempty (hr.trans_le hj)
  calc
    _ = ∑ i ∈ U, A.mass i * R := sum_mul ..
    _ ≤ ∑ i ∈ U, A.mass i * ∑ j ∈ N.varying S, oscillation (A.points i) (N.beta j) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (N.osc_charge (hh i hi) hr (hc i hi)) (A.nonnegative _ (hu hi))
    _ = ∑ j ∈ N.varying S, ∑ i ∈ U, A.mass i * oscillation (A.points i) (N.beta j) := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ ∑ _ ∈ N.varying S, 100*K/ε * min D (s*ε/5) :=
      sum_le_sum fun j _ => (A.local_load W hs he K j hu S (fun i hi => ⟨hn i hi,hh i hi⟩)).trans
        (mul_le_mul_of_nonneg_left (le_min (hd j) (A.net_range W hs he K S j)) (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Threshold.Family

end KiwiLean.R412
