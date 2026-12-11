import KiwiLean.WestDiagonal.WestProfileRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

namespace KiwiLean.Wave56_7

open scoped PowerSeries
local notation "d" => PowerSeries.derivative
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
noncomputable section

section
variable {K : Type*} [CommRing K] (A : PowerSeries K) (x : K)
private theorem west_derivative_natCast (n : ℕ) : d (n : PowerSeries K) = 0 := by
  rw [← map_natCast PowerSeries.C]
  exact PowerSeries.derivative_C
private theorem west_derivative_ofNat (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n : PowerSeries K) = 0 := by
  rw [← map_ofNat PowerSeries.C]
  exact PowerSeries.derivative_C
local notation "Xc" => PowerSeries.C x

private def eulerianDerivative1 (u v : PowerSeries K) : PowerSeries K :=
  u^2 * v - u * v + u
private def eulerianDerivative2 (u v : PowerSeries K) : PowerSeries K :=
  2 * u^3 * v^2 - 3 * u^2 * v^2 + 3 * u^2 * v + u * v^2 - 2 * u * v + u
private def eulerianDerivative3 (u v : PowerSeries K) : PowerSeries K :=
  6 * u^4 * v^3 - 12 * u^3 * v^3 + 12 * u^3 * v^2 + 7 * u^2 * v^3 - 14 * u^2 * v^2 + 7 * u^2 * v - u * v^3 + 3 * u * v^2 - 3 * u * v + u

private theorem eulerianDerivStep1 (h : d A = A * (1-Xc+Xc*A)) :
    d A = eulerianDerivative1 A Xc := by
  unfold eulerianDerivative1
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

private theorem eulerianDerivStep2 (h : d A = A * (1-Xc+Xc*A)) :
    d (eulerianDerivative1 A Xc) = eulerianDerivative2 A Xc := by
  unfold eulerianDerivative2 eulerianDerivative1
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

private theorem eulerianDerivStep3 (h : d A = A * (1-Xc+Xc*A)) :
    d (eulerianDerivative2 A Xc) = eulerianDerivative3 A Xc := by
  unfold eulerianDerivative3 eulerianDerivative2
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

private theorem eulerianDerivStep4 (h : d A = A * (1-Xc+Xc*A)) :
    d (eulerianDerivative3 A Xc) = eulerianDerivative4 A Xc := by
  unfold eulerianDerivative4 eulerianDerivative3
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

private theorem eulerianDerivStep5 (h : d A = A * (1-Xc+Xc*A)) :
    d (eulerianDerivative4 A Xc) = eulerianDerivative5 A Xc := by
  unfold eulerianDerivative5 eulerianDerivative4
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

private theorem eulerianDerivStep6 (h : d A = A * (1-Xc+Xc*A)) :
    d (eulerianDerivative5 A Xc) = eulerianDerivative6 A Xc := by
  unfold eulerianDerivative6 eulerianDerivative5
  simp [Derivation.leibniz,map_add,map_sub,PowerSeries.derivative_pow,west_derivative_natCast,(west_derivative_ofNat (K := K) 2), (west_derivative_ofNat (K := K) 3), (west_derivative_ofNat (K := K) 4), (west_derivative_ofNat (K := K) 5), (west_derivative_ofNat (K := K) 6), (west_derivative_ofNat (K := K) 7), (west_derivative_ofNat (K := K) 10), (west_derivative_ofNat (K := K) 12), (west_derivative_ofNat (K := K) 14), (west_derivative_ofNat (K := K) 15), (west_derivative_ofNat (K := K) 20), (west_derivative_ofNat (K := K) 24), (west_derivative_ofNat (K := K) 31), (west_derivative_ofNat (K := K) 45), (west_derivative_ofNat (K := K) 50), (west_derivative_ofNat (K := K) 60), (west_derivative_ofNat (K := K) 63), (west_derivative_ofNat (K := K) 100), (west_derivative_ofNat (K := K) 120), (west_derivative_ofNat (K := K) 124), (west_derivative_ofNat (K := K) 180), (west_derivative_ofNat (K := K) 186), (west_derivative_ofNat (K := K) 315), (west_derivative_ofNat (K := K) 360), (west_derivative_ofNat (K := K) 390), (west_derivative_ofNat (K := K) 540), (west_derivative_ofNat (K := K) 602), (west_derivative_ofNat (K := K) 630), (west_derivative_ofNat (K := K) 720), (west_derivative_ofNat (K := K) 780), (west_derivative_ofNat (K := K) 2100), (west_derivative_ofNat (K := K) 2408), (west_derivative_ofNat (K := K) 2520), (west_derivative_ofNat (K := K) 3360), (west_derivative_ofNat (K := K) 3612), (west_derivative_ofNat (K := K) 6300), (west_derivative_ofNat (K := K) 6720), h]
  ring

theorem west_eulerian_derivatives (h : d A = A * (1-Xc+Xc*A)) :
    (d^[4]) A = eulerianDerivative4 A Xc ∧
    (d^[5]) A = eulerianDerivative5 A Xc ∧
    (d^[6]) A = eulerianDerivative6 A Xc := by
  have E₁ : (d^[1]) A = eulerianDerivative1 A Xc := by simpa using eulerianDerivStep1 A x h
  have E₂ : (d^[2]) A = eulerianDerivative2 A Xc := by
    rw [Function.iterate_succ_apply',E₁,eulerianDerivStep2 A x h]
  have E₃ : (d^[3]) A = eulerianDerivative3 A Xc := by
    rw [Function.iterate_succ_apply',E₂,eulerianDerivStep3 A x h]
  have E₄ : (d^[4]) A = eulerianDerivative4 A Xc := by
    rw [Function.iterate_succ_apply',E₃,eulerianDerivStep4 A x h]
  have E₅ : (d^[5]) A = eulerianDerivative5 A Xc := by
    rw [Function.iterate_succ_apply',E₄,eulerianDerivStep5 A x h]
  have E₆ : (d^[6]) A = eulerianDerivative6 A Xc := by
    rw [Function.iterate_succ_apply',E₅,eulerianDerivStep6 A x h]
  exact ⟨E₄,E₅,E₆⟩

end
#print axioms west_eulerian_derivatives
end
end KiwiLean.Wave56_7
