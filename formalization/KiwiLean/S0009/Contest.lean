import KiwiLean.S0009.PeakCharge
import Mathlib.MeasureTheory.Measure.Prod

/-! The chance that the killed continuation beats the preliminary
maximum is at most an absolute constant divided by the preliminary
crossing length in drift units. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def Contest (V : Tilt) : Set (Word × Word) :=
  {p | ∀ z, ∃ a, V.height p.1 z ≤ V.height p.2 a+1}

def prize (V : Tilt) (j : ℕ) :=
  (V.Peak (j+128))ᶜ ×ˢ V.Peak j

lemma contest_cover (V : Tilt) (N : ℕ) :
    V.Contest ⊆ (⋃ j ∈ Finset.range N, V.prize j) ∪ (univ ×ˢ V.Peak N) := by
  intro w h
  by_cases q : w.2 ∈ V.Peak N
  · exact Or.inr ⟨mem_univ _,q⟩
  left
  have E : ∃ k : ℕ, w.2 ∉ V.Peak k := ⟨N,q⟩
  classical
  have A := Nat.find_spec E
  have B := Nat.find_min' E q
  have P : Nat.find E ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero] at A
    exact A ⟨0,V.height_nn _ _⟩
  let j := Nat.find E-1
  have U : w.2 ∈ V.Peak j := by
    by_contra v
    have H := Nat.find_min' E (m := j) v
    unfold j at H
    omega
  have D : w.1 ∉ V.Peak (j+128) := by
    rintro ⟨z,hz⟩
    obtain ⟨a,g⟩ := h z
    have F : (Nat.find E:ℝ) = j+1 := by exact_mod_cast (show Nat.find E=j+1 by unfold j;omega)
    exact A ⟨a,by linarith⟩
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by unfold j;omega),D,U⟩

def contestConstant := capacity*(4/chargeRate)+capacity
lemma contestConstant_pos : 0 < contestConstant := by
  have := capacity_pos
  have := chargeRate_pos
  unfold contestConstant
  positivity

theorem contest_bound (V : Tilt) {h N : ℕ} (p : 0 < h) (g : 4*(N+128:ℝ) ≤ h*V.speed)
    (q : V.speed*(N+128:ℝ) ≤ 1/8) (u : h*V.speed*charge N ≤ 1) :
    ((V.through h).prod V.experiment).real V.Contest ≤ contestConstant/(h*V.speed) := by
  let H := h*V.speed
  have S := V.speed_pos
  have hp : 0 < H := by unfold H;positivity
  have C := capacity_pos
  have Q := chargeRate_pos
  let μ := (V.through h).prod V.experiment
  have B (j : ℕ) (hj : j < N) : μ.real (V.prize j) ≤
      capacity*(4/chargeRate)/H*(account H (j+1)-account H j) := by
    have L : (j:ℝ) ≤ N := by exact_mod_cast hj.le
    have R := V.avoid_charge j (h := h) (by linarith) (by nlinarith)
    unfold μ prize
    rw [measureReal_prod_prod]
    have K : 0 ≤ account H j := (exp_pos _).le
    apply (mul_le_mul R (V.killed_charge j) measureReal_nonneg K).trans
    change account H j*(capacity*charge j) ≤ _
    apply le_of_eq_of_le (show account H j*(capacity*charge j) = capacity*(account H j*charge j) by ring)
    exact (mul_le_mul_of_nonneg_left (account_drop hp j) C.le).trans_eq (by ring)
  have F : (∑ j ∈ Finset.range N, μ.real (V.prize j)) ≤ capacity*(4/chargeRate)/H := by
    apply (Finset.sum_le_sum (s := Finset.range N) (fun j hj => B _ (Finset.mem_range.mp hj))).trans
    rw [←Finset.mul_sum,Finset.sum_range_sub]
    apply mul_le_of_le_one_right (by positivity)
    have D : account H N ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg Q.le hp.le) (charge_pos _).le))
    exact (sub_le_self _ (exp_pos _).le).trans D
  have T : μ.real (univ ×ˢ V.Peak N) ≤ capacity/H := by
    unfold μ
    rw [measureReal_prod_prod,probReal_univ,one_mul]
    apply (V.killed_charge N).trans
    rw [le_div_iff₀ hp]
    change H * charge N ≤ 1 at u
    linarith [mul_le_mul_of_nonneg_left u C.le]
  apply (measureReal_mono (V.contest_cover N)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add ((measureReal_biUnion_finset_le _ _).trans F) T).trans_eq
    (by rw [←add_div];rfl)

end Tilt
end KiwiLean.S0009
