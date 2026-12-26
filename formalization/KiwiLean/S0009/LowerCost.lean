import KiwiLean.S0009.Moderate
import KiwiLean.S0009.PeakChoice

/-! The matching lower estimate with a stable spatial and
occupation margin. The constants depend on no walk parameters. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt
def lowerConstant := exp (-10)*goodRate*localConstant (exp (-10)/160)*paid

lemma lowerConstant_pos : 0 < lowerConstant := by
  have := goodRate_pos
  have := localConstant_pos (by positivity : 0 < exp (-10)/160)
  have := paid_pos
  unfold lowerConstant
  positivity

lemma lower_scale {V : Tilt} {n h : ℕ} {x y : ℝ} (p : 0 < y)
    (s : y^2*(x*exp (-x)) = paid)
    (b : exp (-10)*exp (-(y^2)/2) ≤ V.fee h n*V.speed^2) :
    lowerConstant*price y ≤ V.fee h n * (goodRate*V.speed^2/y *
      (localConstant (exp (-10)/160)*x*exp (-x))) := by
  have G := goodRate_pos
  have L := localConstant_pos (by positivity : 0 < exp (-10)/160)
  have E := paid_pos
  apply le_trans (b := V.fee h n*V.speed^2 *
    (goodRate*localConstant (exp (-10)/160)*paid/y^3))
  · apply le_trans _ (mul_le_mul_of_nonneg_right b (by positivity))
    unfold lowerConstant price
    exact le_of_eq (by ring)
  rw [←s]
  exact le_of_eq (by field_simp)

lemma lower_remains {V : Tilt} {h : ℕ} {x y : ℝ} (p : 0 < y)
    (s : smoothConstant*pastFee (h*V.speed) x ≤ goodRate) :
    goodRate*V.speed^2/y ≤ atomConstant*V.speed^2/y -
      smoothConstant*V.speed^2/y*pastFee (h*V.speed) x := by
  have H := mul_le_mul_of_nonneg_right s (show 0 ≤ V.speed^2/y by positivity)
  unfold goodRate at H ⊢
  field_simp at H ⊢
  linarith

lemma three_widths {V : Tilt} {x y : ℝ} {h : ℕ} (p : 65536 ≤ y) (q : 2*x ≤ y)
    (l : y^2+3 ≤ h*V.speed) :
    ∃ a b : ℕ, h = a+b+a ∧ y^2/8 ≤ a*V.speed ∧
      y^2/8 ≤ (↑(a+b:ℕ):ℝ)*V.speed ∧ 4*x < b*V.speed := by
  let a := h/3
  let b := h-a-a
  have E : (h:ℝ) ≤ 3*a+2 := by exact_mod_cast (show h ≤ 3*a+2 by unfold a;omega)
  have H : y^2/8 ≤ a*V.speed := by
    nlinarith [mul_le_mul_of_nonneg_right E V.speed_pos.le,V.speed_lt]
  have B : a*V.speed ≤ b*V.speed :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold b a;omega)) V.speed_pos.le
  exact ⟨a,b,by unfold b a;omega,H,H.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right _ _)) V.speed_pos.le),by nlinarith⟩

theorem lower_cost {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ) :
    ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, y ≤ 2*log n →
      lowerConstant*price y ≤ μ.real (Witness n y) := by
  filter_upwards [calibrated,eventually_ge_atTop (65536:ℝ)] with y h p
  intro n d
  obtain ⟨x,xp,q,s,F,K⟩ := h
  obtain ⟨V,heat,tiny,sp⟩ := moderate p d
  let h := ⌈(y^2+3)/V.speed⌉₊
  have T := V.speed_pos
  have Y : 0 < y := by linarith
  have L : y^2+3 ≤ h*V.speed := (div_le_iff₀ T).mp (Nat.le_ceil _)
  have U : h*V.speed ≤ y^2+4 := by
    have H : (h:ℝ) < (y^2+3)/V.speed+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ T).mp (show (h:ℝ)-1 < (y^2+3)/V.speed by linarith)]
  obtain ⟨a,b,e,l,m,r⟩ := three_widths p q L
  have P : 512 ≤ y := by linarith
  have G := goodRate_pos
  have A : 0 ≤ goodRate*V.speed^2/y := by positivity
  have B : V.speed*x ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_left (show 8*x ≤ y^2 by nlinarith) T.le]
  have H := V.witness_lower S e xp Y heat L U (by nlinarith) r
    (V.smooth P sp l) (V.smooth P sp m) (V.smooth P sp l)
    (V.solid P q sp heat L U) A (lower_remains Y (F _ (by positivity) U))
  apply le_trans _ H
  apply (lower_scale Y s (V.fee_bounds sp tiny heat (by linarith) U).1).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (K V B _) A) (V.fee_pos _ _).le

end Tilt
end KiwiLean.S0009
