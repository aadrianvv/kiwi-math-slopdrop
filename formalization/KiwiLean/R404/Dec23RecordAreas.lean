import KiwiLean.R404.Dec23CylinderBias
import KiwiLean.R404.Dec23ShieldExactWindows
import KiwiLean.R404.TriangularOrdinaryShieldRoot

/-! Quadratic support growth of the *actual* root, bridge, ring and closed record
cylinders, including all six orientations, at every integer translate. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem scaled_window_card (l : ℕ) (a b c d : ℤ)
    (hx : b-a≤12) (hy : d-c≤12) : (shieldWindow l a b c d).ncard≤(12*(l+1))^2 := by
  have one (u v : ℤ) (le : v-u≤12) : (Icc (u*(l:ℤ)) (v*(l:ℤ))).ncard≤12*(l+1) := by
    have I : Icc (u*(l:ℤ)) (v*(l:ℤ))=(Finset.Icc (u*(l:ℤ)) (v*(l:ℤ)):Set ℤ) := by simp
    rw [I,Set.ncard_coe_finset,Int.card_Icc]
    have H := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg l)
    rw [sub_mul] at H
    omega
  have box : shieldWindow l a b c d=Icc (a*(l:ℤ)) (b*(l:ℤ)) ×ˢ Icc (c*(l:ℤ)) (d*(l:ℤ)) := by
    ext z
    constructor
    · rintro ⟨x,xx,y,yy⟩
      exact ⟨⟨x,xx⟩,⟨y,yy⟩⟩
    · rintro ⟨⟨x,xx⟩,⟨y,yy⟩⟩
      exact ⟨x,xx,y,yy⟩
  rw [box,Set.ncard_prod,pow_two]
  exact Nat.mul_le_mul (one a b hx) (one c d hy)

theorem closed_card (k l : ℕ) (i : ShieldClosedIndex) :
    (literalShieldClosedTest k l i).sites.card≤(12*(l+1))^2 := by
  let S := (literalShieldClosedTest k l i).sites
  have E : (S:Set Site)=shieldClosedWindow k l i := Set.Finite.coe_toFinset _
  change S.card≤_
  rw [←Set.ncard_coe_finset S,E]
  have hw : shieldClosedHalfWidth i≤2 := by unfold shieldClosedHalfWidth; split <;> norm_num
  unfold shieldClosedWindow
  split_ifs <;> apply scaled_window_card <;> omega

theorem bridge_card (l : ℕ) (i : ShieldOpenIndex) (hi : i.1≠0) :
    (literalShieldBridgeTest l i).sites.card≤(12*(l+1))^2 := by
  let S := (literalShieldBridgeTest l i).sites
  have E : (S:Set Site)=shieldOpenWindow l i := Set.Finite.coe_toFinset _
  change S.card≤_
  rw [←Set.ncard_coe_finset S,E,shieldOpenWindow,ite_eq_right hi]
  apply scaled_window_card <;> omega

theorem root_card (l : ℕ) : (literalRootBridgeTest l).sites.card≤(12*(l+1))^2 := by
  let S := (literalRootBridgeTest l).sites
  have E : (S:Set Site)=shieldRootWindow l := Set.Finite.coe_toFinset _
  change S.card≤_
  rw [←Set.ncard_coe_finset S,E,shieldRootWindow]
  apply scaled_window_card <;> norm_num

theorem ring_card (l : ℕ) (z : Site) :
    (SupportedColorTest.annularOpenTest z l).sites.card≤(12*(l+1))^2 := by
  change (finite_boxAround z l).toFinset.card≤_
  rw [←Set.ncard_eq_toFinset_card _ (finite_boxAround z l), ncard_boxAround]
  exact Nat.pow_le_pow_left (by omega : 2*l+1≤12*(l+1)) _

theorem supported_bias_lower (T : SupportedColorTest) {l : ℕ} (p : Icc (0:ℝ) 1)
    (area : T.sites.card≤(12*(l+1))^2) (small : |(p:ℝ)-1/2| *((l:ℝ)+1)≤1/100) :
    ((siteLaw FiniteBias.half).real T.event)^2/2≤(siteLaw p).real T.event :=
  cylinder_lower_of_area T.reads p (square_area_budget area small)

#print axioms closed_card
#print axioms supported_bias_lower
end
end KiwiLean.R404.Triangular.RecordCross
