import KiwiLean.S0009.Twin
import KiwiLean.S0009.PassPrice

/-! The two-site return kernel. At a positive distance its matrix
has equal diagonal entries and equal off-diagonal entries under
geometric killing. In particular total visits to the pair have a
geometric tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

namespace Tilt
variable (V : Tilt)

def corr (z : ℤ) := V.r^z.natAbs
def escape (z : ℤ) := V.speed/(1-(V.corr z)^2)

@[simp] lemma corr_neg (z : ℤ) : V.corr (-z) = V.corr z := by simp [corr]
@[simp] lemma escape_neg (z : ℤ) : V.escape (-z) = V.escape z := by simp [escape]

lemma corr_pos (z : ℤ) : 0 < V.corr z := pow_pos V.rp _

lemma corr_lt {z : ℤ} (e : z ≠ 0) : V.corr z < 1 :=
  pow_lt_one₀ V.rp.le V.ru (by omega : z.natAbs ≠ 0)

lemma corr_sq_lt {z : ℤ} (e : z ≠ 0) : (V.corr z)^2 < 1 :=
  pow_lt_one₀ (V.corr_pos _).le (V.corr_lt e) (by decide)

lemma escape_pos {z : ℤ} (e : z ≠ 0) : 0 < V.escape z :=
  div_pos V.speed_pos (sub_pos.mpr (V.corr_sq_lt e))

lemma killed_return : V.killed.law.real (Tick {0} 1) = 1 - V.speed := by
  rw [V.killed.split_real (tick_stop _ _) (by intro h; exact (tick_pos h).1 rfl),
    tick_one_branch,tick_one_branch,show -step true = -1 by decide,show -step false = 1 by decide,
    V.down,V.up]
  simp only [killed,speed]
  field_simp
  ring

lemma return_eq (n : ℕ) :
    V.killed.law.real (Tick {0} n) = V.drift.law.real (Tick {0} n) := by
  cases n with
  | zero => simp [measureReal_def]
  | succ n =>
    rw [V.law_real (z := 0) (fun _ hw => (tick_pos hw).2),zpow_zero,one_mul]

lemma drift_return : V.drift.law.real (Tick {0} 1) = 1 - V.speed := by
  rw [←V.return_eq,V.killed_return]

lemma drift_visits {z : ℕ} (p : 0 < z) (n : ℕ) :
    V.drift.law.real (Tick {↑z} (n+1)) = (1-V.speed)^n := by
  rw [Coin.visit_law,←pass_tick (by positivity : (z:ℤ) ≠ 0),
    V.drift_pass,V.drift_return,one_mul]

lemma killed_visits {z : ℤ} (e : z ≠ 0) (n : ℕ) :
    V.killed.law.real (Tick {z} (n+1)) = V.corr z * (1-V.speed)^n := by
  rw [Coin.visit_law,←pass_tick e,V.killed_pass,V.killed_return,corr]

lemma twin_id {z : ℤ} (e : z ≠ 0) :
    V.killed.law.real (Twin z 0) = (1-V.killed.law.real (Twin 0 z))*V.corr z ∧
    1-V.speed = V.killed.law.real (Twin 0 z) + V.killed.law.real (Twin z 0)*V.corr z := by
  have B := V.killed.tick_real e
  have C := V.killed.tick_real e.symm
  rw [sub_zero,←pass_tick e,V.killed_pass] at B
  rw [zero_sub,V.killed_return,V.killed_pass,Int.natAbs_neg] at C
  exact ⟨by unfold corr; linarith,C⟩

lemma twin_stay {z : ℤ} (e : z ≠ 0) : V.killed.law.real (Twin 0 z) = 1-V.escape z := by
  obtain ⟨f,g⟩ := V.twin_id e
  rw [f] at g
  have H := sub_pos.mpr (V.corr_sq_lt e)
  unfold escape
  field_simp
  linarith

lemma twin_switch {z : ℤ} (e : z ≠ 0) : V.killed.law.real (Twin z 0) = V.escape z*V.corr z := by
  rw [(V.twin_id e).1,V.twin_stay e,sub_sub_cancel]

lemma twin_total {z : ℤ} (e : z ≠ 0) :
    V.killed.law.real (Tick {0,z} 1) = 1-V.speed/(1+V.corr z) := by
  rw [twin_partition e.symm,measureReal_union (twin_disjoint _ _) (word_meas _)
    (V.killed.finite (twin_stop _ _)) (V.killed.finite (twin_stop _ _)),
    V.twin_stay e,V.twin_switch e,escape]
  have C := V.corr_pos z
  have B := sub_pos.mpr (V.corr_sq_lt e)
  field_simp
  ring

end Tilt
end KiwiLean.S0009
