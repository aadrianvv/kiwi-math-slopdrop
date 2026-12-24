import KiwiLean.R404.Dec24LengthCalibration
/-! A genuinely uniform finite-window law from pathwise estimates whose constants
were selected before the path. On the contrary choose, at every bad real scale,
one of its bad biases; elsewhere keep the critical bias. No regularity or
measurability of a deterministic bias path is needed for Nolin's estimates.
This argument would be false if a modulus of continuity of the path were imposed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter
open scoped Topology

theorem diagonal_uniform {I B:Type*} {F:Filter I} (b₀:B) {Cond Test:I→B→Prop}
    (base:∀ᶠ i in F,Cond i b₀)
    (paths:∀ p:I→B,(∀ᶠ i in F,Cond i (p i))→∀ᶠ i in F,Test i (p i)) :
    ∀ᶠ i in F,∀ b:B,Cond i b→Test i b := by
  classical
  let Bads:=fun i=>∃ b,Cond i b ∧ ¬Test i b
  let p:=fun i=>if h:Bads i then h.choose else b₀
  have admissible:∀ᶠ i in F,Cond i (p i):=by
    filter_upwards [base] with i ok
    by_cases h:Bads i
    · simpa only [p,dite_eq_left h] using h.choose_spec.1
    · simpa only [p,dite_eq_right h] using ok
  filter_upwards [paths p admissible] with i hi b hb
  by_contra ht
  have h:Bads i:=⟨b,hb,ht⟩
  exact h.choose_spec.2 (by simpa only [p,dite_eq_left h] using hi)

/-- A fixed integer threshold for *all* biases within the stated scaled window. -/
theorem unit_bias_uniform {Test:ℝ→Bias→Prop}
    (paths:∀ p:ℝ→Bias,(∀ᶠ R:ℝ in atTop, |(p R:ℝ)-1/2|≤1*R^(-(3/4:ℝ))) →
       ∀ᶠ R:ℝ in atTop,Test R (p R)) :
    ∃ lmin:ℕ,0<lmin ∧ ∀ l:ℕ,lmin≤l→∀ p:Bias,
        |(p:ℝ)-1/2| *(l:ℝ)^(3/4:ℝ)≤1→Test l p := by
  let Cond:=fun (R:ℝ)(p:Bias)=>|(p:ℝ)-1/2|≤1*R^(-(3/4:ℝ))
  have base:∀ᶠ R:ℝ in atTop,Cond R KiwiLean.R398.Arm.critical := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    change |(1/2:ℝ)-1/2|≤1*R^(-(3/4:ℝ))
    rw [sub_self,abs_zero,one_mul];exact Real.rpow_nonneg rp.le _
  obtain ⟨R₀,ok⟩:=eventually_atTop.mp (diagonal_uniform KiwiLean.R398.Arm.critical (Test:=Test) base paths)
  use max 1 ⌈R₀⌉₊, (show 0<(1:ℕ) by decide).trans_le (le_max_left _ _)
  intro l lo p band
  have origin:0<l:=(show 0<(1:ℕ) by decide).trans_le ((le_max_left _ _).trans lo)
  have re:(0:ℝ)<l:=by exact_mod_cast origin
  apply ok l ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans lo))) p
  have H := (le_div_iff₀ (Real.rpow_pos_of_pos re (3/4:ℝ))).mpr band
  simpa only [Cond,one_mul,Real.rpow_neg re.le,one_div] using H
#print axioms diagonal_uniform
#print axioms unit_bias_uniform
end KiwiLean.R404.Triangular.OrdinaryArms
