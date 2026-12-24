module

public import KiwiLean.SpeyerP2bcSupport.RankCap

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def insertQuotientRoot (u : ℝ) (P : ℝ[X]) : ℝ[X] := (1-C u*X)*P

/-- Adding the contributions before the rank-completion pivot, between the
pivot and last slot, and after the last slot leaves just one corrected factor. -/
theorem insertion_three_regions (p b l : ℝ) (hpb : p ≠ b) (hpl : p ≠ l) (P : ℝ[X]) :
    C ((p-b)⁻¹) * (C b * insertQuotientRoot b P - C p * insertQuotientRoot p P) +
      C ((p-l)⁻¹) * (C p * (insertQuotientRoot p P - insertQuotientRoot l P)) =
    -insertQuotientRoot b P := by
  let a := (p-b)⁻¹
  let d := (p-l)⁻¹
  have ha : a*(p-b)=1 := inv_mul_cancel₀ (sub_ne_zero.mpr hpb)
  have hd : d*(p-l)=1 := inv_mul_cancel₀ (sub_ne_zero.mpr hpl)
  change C a * _ + C d * _ = _
  have s (u v : ℝ) : C (u*v) = (C u * C v : ℝ[X]) := map_mul _ _ _
  have A : C a * (C p-C b) = (1:ℝ[X]) := by rw [←map_sub,←s,ha,map_one]
  have D : C d * (C p-C l) = (1:ℝ[X]) := by rw [←map_sub,←s,hd,map_one]
  unfold insertQuotientRoot
  calc
    _ = -(C a*(C p-C b)) * (1-(C b+C p)*X)*P -
        (C d*(C p-C l))*C p*X*P := by ring
    _ = _ := by rw [A,D]; ring

theorem insertion_pivot_last (p b : ℝ) (hpb : p ≠ b) (P : ℝ[X]) :
    C ((p-b)⁻¹) * (C b*P-C p*P) = -P := by
  have h : (p-b)⁻¹ * (p-b) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hpb)
  have H : C ((p-b)⁻¹) * (C p-C b) = (1:ℝ[X]) := by rw [←map_sub,←map_mul,h,map_one]
  calc
    _ = -(C ((p-b)⁻¹) * (C p-C b))*P := by ring
    _ = _ := by rw [H]; ring

theorem insertion_pivot_correction (b l : ℝ) (P : ℝ[X]) (k : ℕ) :
    (insertQuotientRoot b P - insertQuotientRoot l P).coeff (k+1) =
      (l-b)*P.coeff k := by
  have H : insertQuotientRoot b P - insertQuotientRoot l P = (C (l-b)*P)*X := by
    unfold insertQuotientRoot
    rw [map_sub]
    ring
  rw [H,coeff_mul_X,coeff_C_mul]

#print axioms insertion_three_regions
#print axioms insertion_pivot_correction
end KiwiLean.Speyer.Structure.Cells
