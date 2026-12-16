import KiwiLean.R412.WindowCharge

/-!
# R412 §5: density on a quotient ball, one edge and net

We pass from genuine quotient comparisons to at most two bounded
windows. A nonexceptional label stays in one window, even when the
ball crosses the seam. The exceptional labels are paid for using the
actual normalized sum. The remaining combinatorial input is the
number of varying profiles on labels and on a short window.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X J I : Type*} [Fintype J]

namespace Net

def charged (N : Net X J) (F : Finset X) (R : ℝ) :=
  (∃ j, R ≤ oscillation F (N.beta j)) ∨
    (R ≤ oscillation F N.gamma ∧ ((N.varying F).card : ℝ) ≤ N.norm)

theorem charged_witness (N : Net X J) {F : Finset X} {R : ℝ} (hr : 0 < R)
    (hc : N.charged F R) : ∃ j, R ≤ oscillation F (N.beta j) :=
  hc.elim id fun h => N.normalized_charge hr h.2 h.1

def Counted (N : Net X J) (S : Finset X) (t M : ℝ) :=
  ∀ T ⊆ S, oscillation T N.gamma ≤ 4*t → ((N.varying T).card : ℝ) ≤ M

end Net

namespace Threshold.Family

variable (A : Family I X) (W : RawNet X J) {s ε K M t R : ℝ} {S : Finset X} {U : Finset I}

theorem circular_charge (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 ≤ K) (hr : 0 < R)
    (ht : 0 ≤ t) (hn : S.Nonempty)
    (hball : ∀ x ∈ S, ∀ y ∈ S, (A.net W hs he K).comparison x y t)
    (hcount : (A.net W hs he K).Counted S t M)
    (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, A.points i ⊆ S)
    (hc : ∀ i ∈ U, (A.net W hs he K).charged (A.points i) R)
    (hsmall : ∀ i ∈ U, oscillation (A.points i) (A.net W hs he K).gamma ≤
      (A.net W hs he K).period/2) :
    (∑ i ∈ U, A.mass i) * R ≤ 2*M * (100*K/ε * min (4*W.norm*t) (s*ε/5)) := by
  let N := A.net W hs he K
  obtain ⟨col,hkeep,hwin⟩ := N.unwrap_ball (S : Set X) hn ht hball
  let B := M * (100*K/ε * min (4*W.norm*t) (s*ε/5))
  have hone (b : Bool) (V : Finset I) (hv : V ⊆ U)
      (hcol : ∀ i ∈ V, ∀ x ∈ A.points i, col x = b) : (∑ i ∈ V, A.mass i) * R ≤ B := by
    let T := S.filter fun x => col x = b
    have ht' : T ⊆ S := filter_subset _ _
    have hsub : ∀ i ∈ V, A.points i ⊆ T := fun i hi x hx =>
      mem_filter.mpr ⟨hh i (hv hi) hx,hcol i hi _ hx⟩
    have heq : ∀ x ∈ T, ∀ y ∈ T, col x = col y := fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hg : oscillation T N.gamma ≤ 4*t :=
      osc_le (by positivity) fun x hx y hy => (abs_le.mp
        (hwin x (ht' hx) y (ht' hy) (heq x hx y hy)).1).2
    have hw : 0 ≤ W.norm := zero_le_one.trans W.norm_ge
    have hb (j : J) : oscillation T (N.beta j) ≤ 4*W.norm*t :=
      osc_le (by positivity) fun x hx y hy => (abs_le.mp
        ((hwin x (ht' hx) y (ht' hy) (heq x hx y hy)).2 j)).2
    apply (A.window_charge W hs he hk hr (hv.trans hu) hsub
      (fun i hi => N.charged_witness hr (hc i (hv hi))) hb).trans
    exact mul_le_mul_of_nonneg_right (hcount T ht' hg)
      (mul_nonneg (by positivity) (le_min (by positivity) (by positivity)))
  let P (i : I) := ∀ x ∈ A.points i, col x = true
  have hh1 := hone true (U.filter P) (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  have hh0 : (∑ i ∈ U with ¬P i, A.mass i) * R ≤ B := by
    apply hone false _ (filter_subset _ _)
    intro i hi x hx
    obtain ⟨hi',hp⟩ := mem_filter.mp hi
    apply Bool.eq_false_of_not_eq_true
    intro ht'
    apply hp
    intro y hy
    exact (hkeep y (hh i hi' hy) x (hh i hi' hx)
      ((abs_le_osc N.gamma hy hx).trans (hsmall _ hi'))).trans ht'
  rw [← sum_filter_add_sum_filter_not U P A.mass,add_mul]
  exact (add_le_add hh1 hh0).trans (le_of_eq (by unfold B; ring))

theorem profile_charge (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 ≤ K) (hr : 0 < R)
    (ht : 0 ≤ t) (hn : S.Nonempty)
    (hball : ∀ x ∈ S, ∀ y ∈ S, (A.net W hs he K).comparison x y t)
    (hcount : (A.net W hs he K).Counted S t M)
    (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, A.points i ⊆ S)
    (hc : ∀ i ∈ U, (A.net W hs he K).charged (A.points i) R) :
    ∑ i ∈ U, A.mass i ≤ 200*K/ε + 2*M * (100*K/ε * min (4*W.norm*t) (s*ε/5)) / R := by
  let N := A.net W hs he K
  let P (i : I) := N.period/2 < oscillation (A.points i) N.gamma
  have hp : U.filter P ⊆ A.labels.filter P := filter_subset_filter _ hu
  rw [← sum_filter_add_sum_filter_not U P A.mass]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg hp (fun _ hi _ =>
      A.nonnegative _ (mem_filter.mp hi).1)).trans (A.exceptional_mass W hs he hk)
  · apply (le_div_iff₀ hr).mpr
    exact A.circular_charge W hs he hk hr ht hn hball hcount ((filter_subset _ _).trans hu)
      (fun i hi => hh i (mem_filter.mp hi).1) (fun i hi => hc i (mem_filter.mp hi).1)
      (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)

end Threshold.Family

end KiwiLean.R412
