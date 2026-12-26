import KiwiLean.R007.BlockLocal
import KiwiLean.R007.GeometricArrays
/-! The terminal count law appearing in §2 of the R007 manuscript, at
the Boltzmann tilt exp(-1/M). Uniform in the integer target and start:
for all indices ≤ C M the upper bound has the genuine N^(-3/2) scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory

def boltzTilt (M:ℝ) (hM:0<M) : KiwiLean.R007.Tilt :=
  ⟨Real.exp (-1/M),Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hM)⟩

private theorem scale_root (x r:ℝ) (hx:0<x) (hr:0<r) :
    (x*Real.sqrt x)*Real.sqrt (Real.pi/((r*x/32)*x^2/4)) =
    Real.sqrt (128*Real.pi/r) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem scale_far (x r:ℝ) (hx:1≤x) (hr:0<r) :
    x*Real.sqrt x*Real.exp (-(r*x/32)) ≤ 1 / (r/64)^2 := by
  have x0 : 0≤x := by linarith
  have root : Real.sqrt x ≤ x := (Real.sqrt_le_iff).mpr ⟨x0, by nlinarith [mul_nonneg x0 (sub_nonneg.mpr hx)]⟩
  have H := Real.add_one_le_exp (r*x/64)
  have E := pow_le_pow_left₀ (show 0≤r*x/64 by positivity)
    (show r*x/64 ≤ Real.exp (r*x/64) by linarith) 2
  have EE : Real.exp (r*x/64)^2=Real.exp (r*x/32) := by
    rw [sq,←Real.exp_add]; congr 1; ring
  rw [EE] at E
  have K : (r/64)^2 * (x*Real.sqrt x) ≤ Real.exp (r*x/32) := by
    calc
      _ ≤ (r/64)^2 * (x*x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left root x0) (sq_nonneg _)
      _ = (r*x/64)^2 := by ring
      _ ≤ _ := E
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  simpa [mul_assoc,mul_comm,mul_left_comm] using K

/-- Uniform nonasymptotic n^(-3/2) anti-concentration for *actual*
integer-valued weighted geometric counts. -/
theorem block_scaled_probability (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) (r:ℝ) (hr:0<r) (hfloor:∀i,r≤1-(p i:ℝ)) (n:ℕ) :
    ((N:ℝ)*Real.sqrt N)*((2*Real.pi)*(chargeLaw b p).real {n}) ≤
      Real.sqrt (128*Real.pi/r)+(2*Real.pi)*(1/(r/64)^2) := by
  have x : (1:ℝ)≤N := by exact_mod_cast hN
  have x0 : 0<(N:ℝ) := by linarith
  have B := block_point_probability N b hN p hp r hr hfloor n
  have C := mul_le_mul_of_nonneg_left B (show 0≤(N:ℝ)*Real.sqrt N by positivity)
  have K := scale_root N r x0 hr
  have L := mul_le_mul_of_nonneg_left (scale_far N r x hr) (show 0≤2*Real.pi by positivity)
  linarith only [C,K,L]

/-- At the actual Boltzmann tilt, a consecutive block with weights
k+1,...,k+2N ≤ C M has a uniform point mass bound, independently of
the rest of the Durfee code. C is arbitrary, not an unspecified bound
depending on N or on the target. -/
theorem terminal_boltzmann_atom (M:ℝ) (hM:0<M) (C:ℝ) (N k:ℕ) (hN:1≤N)
    (hend:((k+2*N:ℕ):ℝ)≤C*M) (n:ℕ) :
    ((N:ℝ)*Real.sqrt N)*((2*Real.pi)*
      (chargeLaw (k+1) (fun i:Fin (2*N)=>geomSuccess (boltzTilt M hM) (k+i.val))).real {n}) ≤
      Real.sqrt (128*Real.pi/Real.exp (-C))+
        (2*Real.pi)*(1/(Real.exp (-C)/64)^2) := by
  apply block_scaled_probability N (k+1) hN _ (fun i=>geomSuccess_ne_zero _ _) _
    (Real.exp_pos _) _ n
  intro i
  change _ ≤ 1-(1-Real.exp (-1/M)^(k+i.val+1))
  rw [sub_sub_cancel,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh : k+i.val+1 ≤ k+2*N := by omega
  have rr : ((k+i.val+1:ℕ):ℝ)≤C*M := (by exact_mod_cast hh : ((k+i.val+1:ℕ):ℝ)≤((k+2*N:ℕ):ℝ)).trans hend
  calc
    -C ≤ -(((k+i.val+1:ℕ):ℝ)/M) := neg_le_neg ((div_le_iff₀ hM).mpr rr)
    _ = _ := by ring

#print axioms terminal_boltzmann_atom
end KiwiLean.R007.BlockFourier
