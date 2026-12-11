module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumInvariant
public import KiwiLean.SpeyerP2aFullSupport.SpeyerConstant

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def gFromH (c : ℕ) (H : ℝ[X]) : ℝ[X] :=
  C ((-1:ℝ)^c) * H.comp (C (-1)*X)

theorem gFromH_coeff (c i : ℕ) (H : ℝ[X]) :
    (gFromH c H).coeff i = (-1:ℝ)^(c+i) * H.coeff i := by
  rw [gFromH,coeff_C_mul,comp_C_mul_X_coeff,pow_add]
  ring

theorem gFromH_connected_coeff_two (H : ℝ[X]) :
    (gFromH 1 H).coeff 2 = -H.coeff 2 := by rw [gFromH_coeff]; norm_num

theorem gFromH_connected_coeff_one (H : ℝ[X]) :
    (gFromH 1 H).coeff 1 = H.coeff 1 := by rw [gFromH_coeff]; norm_num

theorem gFromH_mul (c d : ℕ) (H J : ℝ[X]) :
    gFromH (c+d) (H*J) = gFromH c H * gFromH d J := by
  simp only [gFromH,pow_add,map_mul,mul_comp]
  ring

theorem gFromH_quadratic_of_pair (H J : ℝ[X]) (h0 : H.coeff 0=0) (j0 : J.coeff 0=0) :
    (gFromH 2 (H*J)).coeff 2 = H.coeff 1 * J.coeff 1 := by
  rw [gFromH_coeff,coeff_mul,show Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
  norm_num [Finset.sum_insert, h0,j0]

#print axioms gFromH_quadratic_of_pair
end KiwiLean.Speyer.Structure
