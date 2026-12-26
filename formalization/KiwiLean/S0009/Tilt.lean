import KiwiLean.S0009.CoinStop

/-! Exponential tilting of finite words. The drifted law and the
geometrically killed symmetric law differ by an exact endpoint
factor, including on an arbitrary stopping line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

structure Tilt where
  r : ℝ
  rp : 0 < r
  ru : r < 1

namespace Tilt
variable (V : Tilt)

def drift : Coin where
  up := 1/(1+V.r^2)
  down := V.r^2/(1+V.r^2)
  un := by positivity
  dn := by positivity
  total := by rw [←add_div,div_self (by positivity)]

def killed : Coin where
  up := V.r/(1+V.r^2)
  down := V.r/(1+V.r^2)
  un := by have := V.rp; positivity
  dn := by have := V.rp; positivity
  total := by rw [←add_div,div_le_one (by positivity)]; nlinarith [sq_nonneg (1-V.r)]

def speed := (1-V.r^2)/(1+V.r^2)
def survival := 2*V.r/(1+V.r^2)

lemma speed_pos : 0 < V.speed := by
  have E := V.ru
  have R := V.rp
  exact div_pos (by nlinarith) (by positivity)

lemma speed_lt : V.speed < 1 := by
  have := V.rp
  rw [speed,div_lt_one (by positivity)]
  linarith [sq_pos_of_pos V.rp]

lemma survival_pos : 0 < V.survival := by
  have := V.rp
  unfold survival
  positivity

lemma survival_lt : V.survival < 1 := by
  rw [survival,div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr V.ru)]

lemma survival_eq : V.killed.up + V.killed.down = V.survival := by
  simp only [killed,survival,two_mul,add_div]

lemma drift_eq : V.drift.up + V.drift.down = 1 := by
  simp only [drift,←add_div,div_self (by positivity : 1+V.r^2 ≠ 0)]

lemma drift_diff : V.drift.up - V.drift.down = V.speed := by
  simp only [drift,speed,←sub_div]

lemma ticket (w : Word) :
    V.killed.ticket w = V.r ^ tip w * V.drift.ticket w := by
  have R := V.rp
  induction w with
  | nil => simp
  | cons b w h =>
    rw [Coin.ticket_cons,Coin.ticket_cons,h,tip_cons,zpow_add₀ R.ne']
    cases b <;> simp [step,killed,drift] <;> field_simp

lemma law {A : Set Word} {z : ℤ} (h : ∀ w ∈ A, tip w = z) :
    V.killed.law A = ENNReal.ofReal (V.r^z)*V.drift.law A := by
  rw [Coin.full,Coin.full,←ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [ticket,h _ w.property,ENNReal.ofReal_mul (zpow_nonneg V.rp.le _)]

lemma law_real {A : Set Word} {z : ℤ} (h : ∀ w ∈ A, tip w = z) :
    V.killed.law.real A = V.r^z * V.drift.law.real A := by
  simp only [measureReal_def,V.law h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (zpow_nonneg V.rp.le z)]

end Tilt
end KiwiLean.S0009
