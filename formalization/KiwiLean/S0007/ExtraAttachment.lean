import KiwiLean.S0007.BridgeSeries
import KiwiLean.S0007.NetworkBounds

/-! A sharper, finite version of the last attachment argument in §4.
Let two networks meet only through a unit bridge p--q. Adding a second
edge b--q decreases every cross resistance by at least 1/(2+R_A(b,p)).
If b and p already share a unit bond, this is at least 1/3, without any
large-clique hypothesis. Any additional edges or vertices only help. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W Z : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype Z] [DecidableEq Z]

lemma voltage_drop_of_solution (N : Network V) (s t : V) (f : V → ℝ)
    (h : ∀ i, Cut.fullL N.c f i = Cut.cutDelta s i-Cut.cutDelta t i) (i j : V) :
    voltage N s t i-voltage N s t j = f i-f j := by
  have he := voltage_pair N f i j
  simp_rw [h] at he
  rw [sum_injection] at he
  exact (reciprocity N s t i j).trans he

abbrev unitJoin (A : Network V) (B : Network W) (p : V) (q : W) : Network (V ⊕ W) :=
  bridgeJoin A B p q 1 (by norm_num)

/-- A unit current from a second left terminal to the right attachment has
constant potential on the whole right network, and at least one unit of
potential everywhere on the left. -/
theorem attachment_transfer (A : Network V) (B : Network W) (p : V) (q : W)
    (b i : V) (j : W) :
    voltage (unitJoin A B p q) (.inl b) (.inr q) (.inl i) -
      voltage (unitJoin A B p q) (.inl b) (.inr q) (.inr j) =
      voltage A b p i+1 := by
  let v := voltage A b p
  let f : V ⊕ W → ℝ := Sum.elim (fun l ↦ v l+1) (fun _ ↦ 0)
  have he (z : V ⊕ W) : Cut.fullL (unitJoin A B p q).c f z =
      Cut.cutDelta (.inl b) z-Cut.cutDelta (.inr q) z := by
    rcases z with l|r
    · rw [join_left_L]
      have hL : Cut.fullL A.c (fun j ↦ f (.inl j)) l = Cut.fullL A.c v l := by
        simp [Cut.fullL,f]
      rw [hL]
      change Cut.fullL A.c (voltage A b p) l + _ * (1*((voltage A b p p+1)-0)) = _
      rw [voltage_laplacian,voltage_ground]
      simp [Cut.cutDelta]
    · rw [join_right_L]
      change Cut.fullL B.c (fun _ ↦ 0) r + _*(1*(0-(voltage A b p p+1))) = _
      rw [voltage_ground]
      simp [Cut.fullL,Cut.cutDelta]
  have hh := voltage_drop_of_solution (unitJoin A B p q) (.inl b) (.inr q) f he (.inl i) (.inr j)
  simpa only [f,Sum.elim_inl,Sum.elim_inr,sub_zero] using hh

theorem attachment_loss (A : Network V) (B : Network W) (p : V) (q : W)
    (b i : V) (j : W) :
    let J := unitJoin A B p q
    1/(2+resistance A b p) ≤ resistance J (.inl i) (.inr j) -
       resistance (addUnit J (.inl b) (.inr q)) (.inl i) (.inr j) := by
  dsimp only
  rw [resistance_update,attachment_transfer]
  have h := join_resistance_cross A B p q 1 (by norm_num) b q
  change resistance (unitJoin A B p q) (.inl b) (.inr q) = _ at h
  rw [resistance_self,add_zero,div_one] at h
  rw [h, show 1+(resistance A b p+1)=2+resistance A b p by ring]
  apply div_le_div_of_nonneg_right
  · have hh := (voltage_spec A b p).1 i
    nlinarith only [hh,sq_nonneg (voltage A b p i)]
  · linarith [resistance_nonneg A b p]

/-- Every cross pair loses at least 1/3 on any supernetwork containing
the original core and its extra attachment, using only b--p adjacency
of unit conductance. No assumption whatsoever on the inner structure
of the other component or on the resistances in the new graph. -/
theorem one_third_extra_attachment (A : Network V) (B : Network W) (p : V) (q : W)
    (b : V) (hb : b ≠ p) (hunit : 1 ≤ A.c b p) (C : Network Z) (e : V ⊕ W ↪ Z)
    (hc : ∀ u v, (addUnit (unitJoin A B p q) (.inl b) (.inr q)).c u v ≤ C.c (e u) (e v))
    (i : V) (j : W) :
    resistance C (e (.inl i)) (e (.inr j)) + 1/3 ≤
      resistance (unitJoin A B p q) (.inl i) (.inr j) := by
  have hnon := resistance_nonneg A b p
  have hu := own_bond_drop A b p hb
  have hR : resistance A b p ≤ 1 :=
    (by simpa using mul_le_mul_of_nonneg_right hunit hnon : resistance A b p ≤
      A.c b p*resistance A b p) |>.trans hu
  have hfrac : (1:ℝ)/3 ≤ 1/(2+resistance A b p) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hdrop := attachment_loss A B p q b i j
  have hray := rayleigh_embedded (addUnit (unitJoin A B p q) (.inl b) (.inr q)) C e hc
    (.inl i) (.inr j)
  linarith

#print axioms attachment_transfer
#print axioms one_third_extra_attachment
end KiwiLean.S0007.Electrical
